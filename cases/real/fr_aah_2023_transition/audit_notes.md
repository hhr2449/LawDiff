# 法国 AAH 首月审计结果

**维护问题。** OpenFisca-France #2218 合并后，对 2023 年 9 月已有权利的人，何时能保证其 10 月基础月额至少达到同月按原夫妻口径重算的金额？在本案有效输入内，跌破底线的充要条件是**本人有既有权利、调用方的保留标志为假、个人额严格低于夫妻额**。维护者可据此定位到某个人某个月的标志及其来源。两版软件本身给出相同结果时，底线报告仍能检出损失。[模型与定理](../../../LawDiff/Cases/FrAAH2023Transition.lean) · [审计任务](audit_task.md)

## 固定快照与共同事实

观察同一人在 2023 年 10 月的 `aah_base`。限法国本土、无受抚养子女的夫妻或同类伴侣、一方申请、优先抵减给付为零、无住院或监禁等下游减发。9 月档案决定切换时既有权利，11 月到账时间不进入公式。后续月份的永久退出历史需另行建模。[法令 2022-1694 第 2 条](https://www.legifrance.gouv.fr/jorf/article_jo/JORFARTI000046830064) · [法源、固定版本、参数及上游审阅材料](sources.md)

| 五字段顺序 | 共同输入契约 |
| --- | --- |
| 0 · `S` | 此人切换时是否已有权利，来自独立的 9 月权利资料。 |
| 1 · `F` | 调用方传给 V1 的该人该月保留标志，缺省时为 0。V0 没有这个字段。 |
| 2 · `E` | 同一人的 10 月基础资格，两版共用。 |
| 3、4 · `Rc, Ri` | 分别按夫妻和个人口径归集、月度化的资源额。两者均为任意有符号整数。用于实际家庭时，两额须能回溯至同一组事实。 |

`Valid` 恰好要求前三项各为 0 或 1。对每份报告选同一正整数 `k`，每单位为 `1/(10000 × k)` 欧元。`k` 可随共同资源所需精度选择。模型直接接受已精确编码的输入，资格、资源提取、舍入为现金分及实付均在证明边界之外。

| 固定来源 | 2023 年 10 月实际读取及其转写 |
| --- | --- |
| V0 · `c3ddd91f011a7739ce6a736506217d70d9ebc5da` | `aah_base_ressources.formula_2023_10_01` 只计本人资源，取 `Ri`。`aah_plafond_ressources` 仍从家庭读取 `en_couple`、子女数，对本子域给夫妻上限 `Pc`。`aah_base.formula` 将两者配对。[资源分派](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/openfisca_france/model/prestations/minima_sociaux/aah.py#L184-L215) · [上限与月额](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/openfisca_france/model/prestations/minima_sociaux/aah.py#L481-L532) |
| V1 · `c29e88ec7b1878fe09342c73fc7652f3e6ee50d0` | `aah_base_ressources_conjugalisee/deconjugalisee` 与各自的上限分别配对。`aah_conjugalise_eligible` 是 `Individu` 上按 `MONTH` 定义的布尔输入，默认 `false`。其定义没有从 9 月档案计算标志的公式。`aah_base.formula_2023_10_01` 先读取该标志，分别求夫妻额和个人额，最后在返回语句中依标志作选择。[资源](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/openfisca_france/model/prestations/minima_sociaux/aah.py#L138-L223) · [上限、标志与十月公式](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/openfisca_france/model/prestations/minima_sociaux/aah.py#L489-L603) |
| 两版金额及独立规范 | 两个快照的 10 月参数均为月额 971.37 欧元、原夫妻上限加成 81%。故 `M = Pi = 9713700k`、`Pc = 17581797k`。法律按切换时既有权利决定是否保留更有利的同月金额，夫妻额与个人额相等即转入个人制。[月额依据](https://www.legifrance.gouv.fr/jorf/id/JORFTEXT000047507152) · [夫妻加成调整](https://www.legifrance.gouv.fr/jorf/texte_jo/JORFTEXT000047541289) · [两快照参数 P1](sources.md) |

#2217 的示例指出个人资源配夫妻上限。#2218 的审查讨论保留原夫妻参数供符合过渡条件者继续使用，合并代码将两套资源分开。这些证据解释了修订动机；本案还要检查真实权利和调用标志能否给出同一金额。来源复核支持 9C1 冻结的映射。[问题 #2217](https://github.com/openfisca/openfisca-france/issues/2217) · [合并与审查 #2218](https://github.com/openfisca/openfisca-france/pull/2218)

## 金额、报告与保护性质

记 `A(P,R) = 0`（`E=0`），否则为 `min(M,max(0,P−R))`。上游两版在给付上限中抵减优先给付，子域内该项为零。令夫妻额 `C=A(Pc,Rc)`、个人额 `I=A(M,Ri)`。旧软件为 `V0=A(Pc,Ri)`。新软件在 `F=1` 时取 `max(C,I)`，其余取 `I`。独立的首月规范 `lawExpectation` 同式使用 `S`。[模型与证明](../../../LawDiff/Cases/FrAAH2023Transition.lean) · [法律 2022-1158 第 10 条](https://www.legifrance.gouv.fr/loda/article_lc/LEGIARTI000046188475/2022-08-18)

| 审查对象 | 已核验的关系 |
| --- | --- |
| 转写是否计算独立公式 | `coupleTree_eval`、`individualTree_eval`、`v0Tree_eval`、`v1Tree_eval` 将实际树的 `evalTree` 分别绑定到 `value C/I/V0/V1`。 |
| 软件改版改变谁、变多少 | `versionReport = simplifyReport (pairedDiff v0Tree v1Tree)`（各树共用 `k`）。`versionReport_exact` 证明命中当且仅当 `V0 ≠ V1`。`versionReport_entry_correct` 证明每条生效记录为 `(value V0, value V1, some (V1−V0))`。`version_content`、`simplified_version_content` 分别证明原始、共同简化后的 B1 与 B0 完整内容等价。 |
| 相对独立法律底线变多少 | `floorReport = simplifyReport (pairedDiff coupleTree v1Tree)`。`floorReport_exact` 证明命中当且仅当 `C ≠ V1`。`floorReport_entry_correct` 将每条生效记录绑定到 `(value C, value V1, some (V1−C))`。 |
| 哪些受保护者确有损失 | `LossHolds` 要求 `S=1`，且实际底线报告有一条条件成立、差额为 `some d` 且 `d<0` 的记录。`loss_iff_below_floor` 证明这恰好是 `S=1 ∧ V1<C`。`loss_iff_flags` 在 `Valid` 下将它化为 `S=1 ∧ F=0 ∧ I<C`。 |
| 何时按档案给足首月金额 | `flag_matches_law` 证明 `F=S → V1=lawExpectation`。`protected_floor` 证明再有 `S=1` 即有 `C≤V1`。`flag_impact_iff` 在 `Valid` 下证明 `V1≠lawExpectation ↔ F≠S ∧ I<C`。 |

当 `C<I` 时，任何标志都给较高的个人额，底线报告记录正差额。当 `C=I` 时，两种选择同额。无资格、两额均归零或均已封顶都可出现这一结果。当 `C>I` 时才需核查标志方向：`S=1,F=0` 使既有权利者少领；`S=0,F=1` 使软件金额高于新开权利者的规范额。单侧归零、单侧封顶、负资源也由同一夹取公式覆盖。

## 有效接口见证

取 `k=1`、`(S,F,E,Rc,Ri)=(1,0,1,0,17581797)`。夫妻口径余额为 17581797，封顶后 `C=9713700`。个人口径余额为 `9713700−17581797<0`，所以 `I=0`。旧软件使用 `Pc−Ri=0` 得零；新软件按 `F=0` 也得零。按既有权利取两额较大值得 9713700，即 971.37 欧元。

`interface_amounts` 证明 `Valid` 和五个金额。`interface_reports` 证明两棵版本树均返回 `value 0`，版本报告未命中；夫妻树返回 `value 9713700`，底线报告命中且 `LossHolds` 成立。实际 `ReportContent` 含 **`(value 9713700, value 0, some (−9713700))`**，即少 971.37 欧元。这个见证建立在资源接口上。要把它落实到家庭，需要从同一份收入历史推得这对资源，并取得本人既有权利与实际调用标志。[实际见证和报告证明](../../../LawDiff/Cases/FrAAH2023Transition.lean)

## 转写决定与证据边界

人工逐项核对了十月分派、两套资源和上限，区分了上游缺省标志与独立档案。树中先比较未夹取的余额，再求选中路径的津贴，`award_mono_margin` 证明共同的零下限和给付上限保序，故两种写法在平局和封顶时也同额。两份报告直接调用既有生成器，人工提出的损失条件随后与成立条目的负差额证明等价。核验中仅补完了 `C ≤ max C I` 的算术证明。[完整定向构建输出](audit.build.log)

下一步先建立可回溯至同一家庭的十月资源和标志样例，再在固定快照对照中间量、基础月额、数值类型及边界误差，最后把同一问题、证据和报告交给独立审阅者，记录其判断和投入。当前证据覆盖精确数学转写与接口上的全部有效输入；两快照数值一致性、见证的家庭可实现性及实际使用者评阅仍待取得。
