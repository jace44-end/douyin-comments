/*
 * ============================================================
 * 模拟抖音评论系统实现
 * ------------------------------------------------------------
 * 基于 C 语言 + 多叉树（孩子兄弟表示法的简化版：指针数组）
 * 实现评论的嵌套显示、发表、回复、查找、点赞、删除、统计、
 * 排序以及文件存取等功能。
 *
 * 编译：gcc douyin_comments.c -o douyin_comments
 * 运行：./douyin_comments
 * ============================================================
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _WIN32
#include <windows.h>
#endif

#if defined(_MSC_VER) && _MSC_VER < 1900
#define snprintf _snprintf
#endif

#define MAX_USER       32      /* 用户名最大长度   */
#define MAX_CONTENT    280     /* 评论内容最大长度 */
#define MAX_TIME       32      /* 时间字符串长度   */
#define MAX_LINE       1024    /* 文件读取缓冲     */
#define INIT_CHILD_CAP 4       /* 每个节点初始孩子容量 */
#define DATA_FILE      "comments.dat"

/* ---------- 数据结构定义 ---------- */

typedef struct Comment {
    int id;                         /* 评论编号，唯一标识       */
    int parentId;                   /* 父评论编号，0 表示顶层   */
    char user[MAX_USER];            /* 评论者昵称               */
    char content[MAX_CONTENT];      /* 评论正文                 */
    char time[MAX_TIME];            /* 发布时间                 */
    int likes;                      /* 点赞数                   */
    int childCount;                 /* 直接回复数量             */
    int childCap;                   /* 孩子数组当前容量         */
    struct Comment **children;      /* 指向各条回复的指针数组   */
} Comment;

typedef struct {
    Comment *root;                  /* 虚拟根，不参与显示       */
    int nextId;                     /* 下一个可用的评论编号     */
    int total;                      /* 评论总数（不含虚拟根）   */
} CommentSystem;

/* 文件存取时用的临时记录 */
typedef struct {
    Comment *comment;
    int parentId;
} Record;

/* ---------- 函数声明 ---------- */

static Comment *commentNew(int id, const char *user, const char *content,
                           const char *time, int likes);
static void commentAddChild(Comment *parent, Comment *child);
static Comment *findById(Comment *node, int id);
static int countAll(Comment *node);
static int maxDepth(Comment *node);
static Comment *mostLiked(Comment *node, Comment *best);
static int removeComment(Comment *parent, int id, int *removedCount);
static void freeTree(Comment *node);
static void freeAllChildren(Comment *node);
static void printNode(Comment *node, const char *prefix, int isLast);
static void printTree(CommentSystem *sys);
static void searchByKeyword(Comment *node, const char *key, int *found);
static void sortChildren(Comment *node);
static int cmpLikes(const void *a, const void *b);
static void nowString(char *buf, size_t size);
static void readLine(const char *prompt, char *buf, size_t size);
static int readInt(const char *prompt);
static void sanitize(const char *src, char *dst, size_t size);
static int saveComments(CommentSystem *sys, const char *path);
static int loadComments(CommentSystem *sys, const char *path);
static void loadDemo(CommentSystem *sys);
static void printMenu(void);

/* ============================================================
 * 一、树的基本操作
 * ============================================================ */

/* 创建一个新的评论节点 */
static Comment *commentNew(int id, const char *user, const char *content,
                           const char *time, int likes)
{
    Comment *c = (Comment *)calloc(1, sizeof(Comment));
    if (!c) {
        fprintf(stderr, "内存分配失败，程序终止。\n");
        exit(EXIT_FAILURE);
    }

    c->id = id;
    c->parentId = 0;
    snprintf(c->user, sizeof(c->user), "%s", user);
    snprintf(c->content, sizeof(c->content), "%s", content);
    snprintf(c->time, sizeof(c->time), "%s", time);
    c->likes = likes;
    c->childCount = 0;
    c->childCap = INIT_CHILD_CAP;
    c->children = (Comment **)malloc(sizeof(Comment *) * (size_t)c->childCap);
    if (!c->children) {
        fprintf(stderr, "内存分配失败，程序终止。\n");
        exit(EXIT_FAILURE);
    }
    return c;
}

/* 把一条评论挂到父节点下面；孩子数组不够时自动扩容 */
static void commentAddChild(Comment *parent, Comment *child)
{
    if (!parent || !child) return;

    child->parentId = parent->id;

    if (parent->childCount >= parent->childCap) {
        int newCap = parent->childCap * 2;
        Comment **p = (Comment **)realloc(
            parent->children, sizeof(Comment *) * (size_t)newCap);
        if (!p) {
            fprintf(stderr, "扩容失败，程序终止。\n");
            exit(EXIT_FAILURE);
        }
        parent->children = p;
        parent->childCap = newCap;
    }
    parent->children[parent->childCount++] = child;
}

/* 按编号递归查找评论，找到返回指针，否则返回 NULL */
static Comment *findById(Comment *node, int id)
{
    if (!node) return NULL;
    if (node->id == id) return node;

    for (int i = 0; i < node->childCount; i++) {
        Comment *result = findById(node->children[i], id);
        if (result) return result;
    }
    return NULL;
}

/* 统计以 node 为根的子树中节点数量（不含 node 自身） */
static int countAll(Comment *node)
{
    if (!node) return 0;
    int total = node->childCount;
    for (int i = 0; i < node->childCount; i++) {
        total += countAll(node->children[i]);
    }
    return total;
}

/* 计算子树的高度：叶子节点返回 0 */
static int maxDepth(Comment *node)
{
    if (!node) return 0;
    int depth = 0;
    for (int i = 0; i < node->childCount; i++) {
        int d = maxDepth(node->children[i]) + 1;
        if (d > depth) depth = d;
    }
    return depth;
}

/* 找出子树中点赞数最高的评论 */
static Comment *mostLiked(Comment *node, Comment *best)
{
    if (!node) return best;
    for (int i = 0; i < node->childCount; i++) {
        Comment *c = node->children[i];
        if (!best || c->likes > best->likes) best = c;
        best = mostLiked(c, best);
    }
    return best;
}

/* 删除指定编号的评论及其所有回复，removedCount 返回实际删除条数 */
static int removeComment(Comment *parent, int id, int *removedCount)
{
    if (!parent) return 0;

    for (int i = 0; i < parent->childCount; i++) {
        Comment *child = parent->children[i];

        if (child->id == id) {
            *removedCount = 1 + countAll(child);
            freeTree(child);
            for (int j = i; j < parent->childCount - 1; j++) {
                parent->children[j] = parent->children[j + 1];
            }
            parent->childCount--;
            return 1;
        }

        if (removeComment(child, id, removedCount)) return 1;
    }
    return 0;
}

/* 释放整棵子树 */
static void freeTree(Comment *node)
{
    if (!node) return;
    for (int i = 0; i < node->childCount; i++) {
        freeTree(node->children[i]);
    }
    free(node->children);
    free(node);
}

/* 只释放孩子，保留虚拟根 */
static void freeAllChildren(Comment *node)
{
    if (!node) return;
    for (int i = 0; i < node->childCount; i++) {
        freeTree(node->children[i]);
    }
    node->childCount = 0;
}

/* ============================================================
 * 二、显示与查找
 * ============================================================ */

/* 递归打印一条评论及其楼中楼，prefix 用来画树形连接线 */
static void printNode(Comment *node, const char *prefix, int isLast)
{
    char branch[16];
    snprintf(branch, sizeof(branch), "%s", isLast ? "└── " : "├── ");

    printf("%s%s[ID %4d] %-12s  赞 %-6d  %s\n",
           prefix, branch, node->id, node->user, node->likes, node->time);
    printf("%s%s    %s\n",
           prefix, isLast ? "    " : "│   ", node->content);

    char nextPrefix[1024];
    snprintf(nextPrefix, sizeof(nextPrefix), "%s%s",
             prefix, isLast ? "    " : "│   ");

    for (int i = 0; i < node->childCount; i++) {
        printNode(node->children[i], nextPrefix, i == node->childCount - 1);
    }
}

/* 打印整个评论区 */
static void printTree(CommentSystem *sys)
{
    printf("\n");
    printf("========== 评论区（共 %d 条） ==========\n", sys->total);
    if (sys->root->childCount == 0) {
        printf("（暂时没有评论，快来抢沙发吧～）\n\n");
        return;
    }
    for (int i = 0; i < sys->root->childCount; i++) {
        printNode(sys->root->children[i], "",
                  i == sys->root->childCount - 1);
    }
    printf("======================================\n\n");
}

/* 按关键词递归查找，匹配用户名或评论内容 */
static void searchByKeyword(Comment *node, const char *key, int *found)
{
    if (!node) return;
    for (int i = 0; i < node->childCount; i++) {
        Comment *c = node->children[i];
        if (strstr(c->user, key) || strstr(c->content, key)) {
            printf("  [ID %d] %s：%s  （赞 %d，%s）\n",
                   c->id, c->user, c->content, c->likes, c->time);
            (*found)++;
        }
        searchByKeyword(c, key, found);
    }
}

/* 对每一层的兄弟节点按点赞数降序排序 */
static int cmpLikes(const void *a, const void *b)
{
    Comment *x = *(Comment **)a;
    Comment *y = *(Comment **)b;
    return y->likes - x->likes;
}

static void sortChildren(Comment *node)
{
    if (!node) return;
    if (node->childCount > 1) {
        qsort(node->children, (size_t)node->childCount,
              sizeof(Comment *), cmpLikes);
    }
    for (int i = 0; i < node->childCount; i++) {
        sortChildren(node->children[i]);
    }
}

/* ============================================================
 * 三、工具函数
 * ============================================================ */

/* 获取当前时间字符串 */
static void nowString(char *buf, size_t size)
{
    time_t t = time(NULL);
    struct tm *tm = localtime(&t);
    if (tm) {
        strftime(buf, size, "%Y-%m-%d %H:%M", tm);
    } else {
        snprintf(buf, size, "未知时间");
    }
}

/* 带提示读取一行输入 */
static void readLine(const char *prompt, char *buf, size_t size)
{
    printf("%s", prompt);
    if (fgets(buf, (int)size, stdin)) {
        buf[strcspn(buf, "\r\n")] = '\0';
    } else {
        buf[0] = '\0';
    }
}

/* 读取整数 */
static int readInt(const char *prompt)
{
    char buf[64];
    readLine(prompt, buf, sizeof(buf));
    return atoi(buf);
}

/* 过滤掉会破坏文件格式的字符 */
static void sanitize(const char *src, char *dst, size_t size)
{
    size_t i = 0;
    for (; src[i] && i + 1 < size; i++) {
        char ch = src[i];
        if (ch == '|' || ch == '\n' || ch == '\r' || ch == '\t') {
            ch = ' ';
        }
        dst[i] = ch;
    }
    dst[i] = '\0';
}

/* ============================================================
 * 四、文件存取
 * ============================================================ */

/* 前序遍历写入：格式  id|parentId|昵称|时间|赞数|内容 */
static void saveNode(FILE *fp, Comment *node)
{
    for (int i = 0; i < node->childCount; i++) {
        Comment *c = node->children[i];
        char user[MAX_USER], content[MAX_CONTENT], time[MAX_TIME];
        sanitize(c->user, user, sizeof(user));
        sanitize(c->time, time, sizeof(time));
        sanitize(c->content, content, sizeof(content));

        fprintf(fp, "%d|%d|%s|%s|%d|%s\n",
                c->id, c->parentId, user, time, c->likes, content);
        saveNode(fp, c);
    }
}

static int saveComments(CommentSystem *sys, const char *path)
{
    FILE *fp = fopen(path, "w");
    if (!fp) {
        printf("保存失败：无法打开文件 %s\n", path);
        return 0;
    }
    saveNode(fp, sys->root);
    fclose(fp);
    printf("已保存 %d 条评论到 %s\n", sys->total, path);
    return 1;
}

/* 从文件加载：先建全部节点，再按 parentId 挂到树上 */
static int loadComments(CommentSystem *sys, const char *path)
{
    FILE *fp = fopen(path, "r");
    if (!fp) {
        printf("未找到存档文件：%s\n", path);
        return 0;
    }

    freeAllChildren(sys->root);
    sys->nextId = 1;

    Record *records = NULL;
    int count = 0, cap = 0;
    char line[MAX_LINE];

    while (fgets(line, sizeof(line), fp)) {
        char *field[6];
        int n = 0;
        char *tok = strtok(line, "|");
        while (tok && n < 6) {
            field[n++] = tok;
            tok = strtok(NULL, "|");
        }
        if (n < 6) continue;

        int id = atoi(field[0]);
        int parentId = atoi(field[1]);
        int likes = atoi(field[4]);
        char content[MAX_CONTENT];
        snprintf(content, sizeof(content), "%s", field[5]);
        content[strcspn(content, "\r\n")] = '\0';

        if (count >= cap) {
            cap = cap ? cap * 2 : 8;
            Record *p = (Record *)realloc(records, sizeof(Record) * (size_t)cap);
            if (!p) {
                fprintf(stderr, "内存分配失败，程序终止。\n");
                exit(EXIT_FAILURE);
            }
            records = p;
        }
        records[count].comment = commentNew(id, field[2], content, field[3], likes);
        records[count].parentId = parentId;
        count++;

        if (id >= sys->nextId) sys->nextId = id + 1;
    }
    fclose(fp);

    /* 多轮挂载，直到没有新节点被挂上，避免文件顺序被打乱时出问题 */
    int *done = (int *)calloc((size_t)(count ? count : 1), sizeof(int));
    int progress = 1;
    while (progress && count > 0) {
        progress = 0;
        for (int i = 0; i < count; i++) {
            if (done[i]) continue;
            Comment *parent = (records[i].parentId == 0)
                                  ? sys->root
                                  : findById(sys->root, records[i].parentId);
            if (parent) {
                commentAddChild(parent, records[i].comment);
                done[i] = 1;
                progress = 1;
            }
        }
    }

    /* 父节点丢失的评论作为顶层评论显示，保证数据不丢 */
    for (int i = 0; i < count; i++) {
        if (!done[i]) {
            printf("提示：评论 %d 的父节点不存在，已作为顶层评论显示。\n",
                   records[i].comment->id);
            commentAddChild(sys->root, records[i].comment);
        }
    }

    free(done);
    free(records);
    sys->total = countAll(sys->root);
    printf("已加载 %d 条评论。\n", sys->total);
    return 1;
}

/* 载入一组抖音风格的演示数据 */
static void loadDemo(CommentSystem *sys)
{
    freeAllChildren(sys->root);
    sys->nextId = 1;

    Comment *c1 = commentNew(sys->nextId++, "小柠檬",
        "这个视频太治愈了，已经循环看了好多遍～", "2026-12-18 19:02", 1203);
    Comment *c2 = commentNew(sys->nextId++, "阿泽",
        "同感！背景音乐叫什么呀，好想收藏", "2026-12-18 19:05", 88);
    Comment *c3 = commentNew(sys->nextId++, "小柠檬",
        "好像叫《Sunset Walk》，音乐区里搜得到", "2026-12-18 19:07", 45);
    Comment *c4 = commentNew(sys->nextId++, "代码小白",
        "用多叉树来做评论区，思路一下就清晰了", "2026-12-18 19:10", 233);
    Comment *c5 = commentNew(sys->nextId++, "风轻云淡",
        "数据结构还能这么用，涨知识了", "2026-12-18 19:12", 567);
    Comment *c6 = commentNew(sys->nextId++, "阿泽",
        "谢谢楼主，已经找到啦", "2026-12-18 19:15", 12);

    commentAddChild(sys->root, c1);
    commentAddChild(c1, c2);
    commentAddChild(c2, c3);
    commentAddChild(c2, c6);
    commentAddChild(c1, c4);
    commentAddChild(sys->root, c5);

    sys->total = countAll(sys->root);
    printf("演示数据已载入，共 %d 条评论。\n", sys->total);
}

/* ============================================================
 * 五、菜单与主循环
 * ============================================================ */

static void printMenu(void)
{
    printf("\n");
    printf("========== 模拟抖音评论系统 ==========\n");
    printf("  1. 发表评论        2. 回复评论\n");
    printf("  3. 查看评论区      4. 查找评论\n");
    printf("  5. 点赞评论        6. 删除评论\n");
    printf("  7. 统计信息        8. 按点赞数排序\n");
    printf("  9. 保存评论       10. 加载评论\n");
    printf(" 11. 载入演示数据    0. 退出系统\n");
    printf("======================================\n");
}

int main(void)
{
#ifdef _WIN32
    /* 让 Windows 控制台正确显示 UTF-8 中文与树形符号（65001 = UTF-8） */
    SetConsoleOutputCP(65001);
#endif

    CommentSystem sys;
    sys.root = commentNew(0, "ROOT", "", "", 0);
    sys.nextId = 1;
    sys.total = 0;

    char user[MAX_USER];
    char content[MAX_CONTENT];
    char time[MAX_TIME];
    char key[128];

    printf("欢迎使用模拟抖音评论系统！输入 11 可先载入演示数据体验。\n");

    for (;;) {
        printMenu();
        int op = readInt("请选择操作：");

        switch (op) {
        case 1: {  /* 发表顶层评论 */
            readLine("请输入昵称：", user, sizeof(user));
            readLine("请输入评论内容：", content, sizeof(content));
            if (user[0] == '\0' || content[0] == '\0') {
                printf("昵称和内容都不能为空。\n");
                break;
            }
            nowString(time, sizeof(time));
            Comment *c = commentNew(sys.nextId++, user, content, time, 0);
            commentAddChild(sys.root, c);
            sys.total++;
            printf("发表成功！你的评论编号是 %d。\n", c->id);
            break;
        }
        case 2: {  /* 回复某条评论 */
            int id = readInt("请输入要回复的评论编号：");
            Comment *parent = findById(sys.root, id);
            if (!parent) {
                printf("没有找到编号为 %d 的评论。\n", id);
                break;
            }
            readLine("请输入昵称：", user, sizeof(user));
            readLine("请输入回复内容：", content, sizeof(content));
            if (user[0] == '\0' || content[0] == '\0') {
                printf("昵称和内容都不能为空。\n");
                break;
            }
            nowString(time, sizeof(time));
            Comment *c = commentNew(sys.nextId++, user, content, time, 0);
            commentAddChild(parent, c);
            sys.total++;
            printf("回复成功！回复编号是 %d，已挂在评论 %d 下面。\n",
                   c->id, id);
            break;
        }
        case 3:  /* 查看评论区 */
            printTree(&sys);
            break;
        case 4: {  /* 查找 */
            printf("  --- 查找方式 ---\n");
            printf("  1. 按编号   2. 按用户名/关键词\n");
            int t = readInt("请选择：");
            if (t == 1) {
                int id = readInt("请输入评论编号：");
                Comment *c = findById(sys.root, id);
                if (c) {
                    printf("\n  [ID %d] %s：%s  （赞 %d，%s，%d 条回复）\n",
                           c->id, c->user, c->content, c->likes, c->time,
                           c->childCount);
                } else {
                    printf("没有找到编号为 %d 的评论。\n", id);
                }
            } else if (t == 2) {
                readLine("请输入用户名或关键词：", key, sizeof(key));
                int found = 0;
                searchByKeyword(sys.root, key, &found);
                if (found == 0) printf("没有找到相关内容。\n");
                else printf("共找到 %d 条。\n", found);
            } else {
                printf("无效选择。\n");
            }
            break;
        }
        case 5: {  /* 点赞 */
            int id = readInt("请输入要点赞的评论编号：");
            Comment *c = findById(sys.root, id);
            if (c) {
                c->likes++;
                printf("点赞成功！评论 %d 现在有 %d 个赞。\n", c->id, c->likes);
            } else {
                printf("没有找到编号为 %d 的评论。\n", id);
            }
            break;
        }
        case 6: {  /* 删除 */
            int id = readInt("请输入要删除的评论编号：");
            if (id == 0) {
                printf("不能删除虚拟根节点。\n");
                break;
            }
            int removed = 0;
            if (removeComment(sys.root, id, &removed)) {
                sys.total -= removed;
                printf("删除成功，连同回复共移除 %d 条评论。\n", removed);
            } else {
                printf("没有找到编号为 %d 的评论。\n", id);
            }
            break;
        }
        case 7: {  /* 统计 */
            printf("\n----- 评论区统计 -----\n");
            printf("评论总数：%d 条\n", sys.total);
            printf("顶层评论：%d 条\n", sys.root->childCount);
            printf("最大楼层深度：%d 层\n", maxDepth(sys.root));
            Comment *hot = mostLiked(sys.root, NULL);
            if (hot) {
                printf("最热评论：[ID %d] %s：%s（赞 %d）\n",
                       hot->id, hot->user, hot->content, hot->likes);
            } else {
                printf("最热评论：暂无\n");
            }
            printf("----------------------\n");
            break;
        }
        case 8:  /* 排序 */
            sortChildren(sys.root);
            printf("已按点赞数从高到低重新排列各层评论。\n");
            break;
        case 9:  /* 保存 */
            saveComments(&sys, DATA_FILE);
            break;
        case 10: /* 加载 */
            loadComments(&sys, DATA_FILE);
            break;
        case 11: /* 演示数据 */
            loadDemo(&sys);
            break;
        case 0:  /* 退出 */
            printf("感谢使用，再见！\n");
            freeAllChildren(sys.root);
            free(sys.root);
            return 0;
        default:
            printf("无效操作，请输入 0 ~ 11 之间的数字。\n");
            break;
        }
    }
}
