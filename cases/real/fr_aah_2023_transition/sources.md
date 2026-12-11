# 法国成人残疾津贴（AAH）· 2023 年 10 月过渡与 OpenFisca-France 修订

登记对象是法国成人残疾津贴（allocation aux adultes handicapés）基础月额的计算。法律切换在 2023 年 10 月，软件修订于 2024 年 2 月合并。两个软件快照均回算同一权利月。[审计任务](audit_task.md)

## 法律与适用日期

| 编号 | 正式文本及时间 | 对本案的约束 |
| --- | --- | --- |
| L1 | 法国《购买力紧急保护措施法》2022-1158，2022-08-16，第 10 条 I–III | I 修改《社会保障法典》L.821-1、L.821-3 对配偶的处理。II 对生效时已享有 AAH 且原办法更有利者规定保留。III 交由法令确定实施日期，最迟为 2023-10-01。[法律第 10 条](https://www.legifrance.gouv.fr/loda/article_lc/LEGIARTI000046188475/2022-08-18) |
| L2 | 经法国最高行政法院（Conseil d’État）审议的法令 2022-1694，2022-12-28 制定、12-29 刊登《共和国公报》，第 1、2 条，2023-10-01 生效 | 对有 9 月既有权利者，比较按 9 月 30 日规则和按新规则分别算出的**同一 10 月金额**。旧额严格较高才继续旧算。新额达到或超过旧额即永久结束保留。10 月起新开权利适用个人计算。首月和此后的历史义务见第 2 条及官方说明。[法令原文](https://www.legifrance.gouv.fr/jorf/id/JORFTEXT000046830041) · [第 2 条](https://www.legifrance.gouv.fr/jorf/article_jo/JORFARTI000046830064) |
| L3 | 法令 2023-360，2023-05-11 制定、05-13 刊登，第 1、2 条，2023-10-01 生效。《社会保障法典》D.821-2 的前后版本 | 原夫妻上限比个人标准高 81%。个人化办法取消这一夫妻加成。D.821-2 按年或季核定资源，折成月额，并设基础月额上限。案例固定无受抚养子女，以已经月度化的两种资源额为输入。[原 D.821-2](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000039211076) · [修订原文](https://www.legifrance.gouv.fr/jorf/texte_jo/JORFTEXT000047541289) · [修订后条文](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000047543983) |
| L4 | 法令 2023-328，2023-04-29 制定、04-30 刊登，第 1 条 | 自 2023 年 4 月权利起，基础月额为 971.37 欧元，涵盖本案 10 月。故本子域个人月上限为 971.37，夫妻月上限按原规则推得 1758.1797 欧元。后者是比较阈值。[公报原文](https://www.legifrance.gouv.fr/jorf/id/JORFTEXT000047507152) |
| L5 | 法国 CAF 关于改革的官方问答，解释 2023 年切换 | 十月权利于十一月初支付。既有受益人的保护取决于在册权利与金额比较。付款日不决定采用哪个制度。[CAF 问答](https://caf.fr/allocataires/actualites/actualites-nationales/deconjugalisation-de-l-aah-les-reponses-aux-questions-que-vous-vous-posez) |

## 软件快照与代码位置

| 编号 | 固定版本 | 核对位置及用途 |
| --- | --- | --- |
| V0 | PR 基线提交 `c3ddd91f011a7739ce6a736506217d70d9ebc5da`，2024-02-22，`setup.py` 版本 158.0.1 | 10 月分派已采用个人资源基数。无子女夫妻仍经过含夫妻加成的上限。`aah_base` 取上限减资源，并施加零下限和给付上限。[版本](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/setup.py#L10-L13) · [10 月资源公式](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/openfisca_france/model/prestations/minima_sociaux/aah.py#L184-L218) · [上限及基础月额](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/openfisca_france/model/prestations/minima_sociaux/aah.py#L481-L533) |
| V1 | PR #2218 合并提交 `c29e88ec7b1878fe09342c73fc7652f3e6ee50d0`，2024-02-23，`setup.py` 版本 159.0.0 | 保留夫妻和个人两种资源与上限，新增个人层布尔输入 `aah_conjugalise_eligible`（默认 false）。`aah_base.formula_2023_10_01` 依此选择个人额或两种金额的较大者。[版本](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/setup.py#L10-L13) · [两套资源](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/openfisca_france/model/prestations/minima_sociaux/aah.py#L138-L227) · [上限、标志、选择及下游处理](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/openfisca_france/model/prestations/minima_sociaux/aah.py#L489-L629) |
| P1 | 两侧 10 月参数 | 两个快照的金额表均列 2023-04-01 为 971.37，夫妻加成表均列 2019-11-01 起 0.81。修订在公式中区分上限，保留旧算法需要的参数。[旧金额](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/openfisca_france/parameters/prestations_sociales/prestations_etat_de_sante/invalidite/aah/montant.yaml) · [新金额](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/openfisca_france/parameters/prestations_sociales/prestations_etat_de_sante/invalidite/aah/montant.yaml) · [旧加成](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/openfisca_france/parameters/prestations_sociales/prestations_etat_de_sante/invalidite/aah/majoration_plafond/majoration_plafond_couple.yaml) · [新加成及说明](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/openfisca_france/parameters/prestations_sociales/prestations_etat_de_sante/invalidite/aah/majoration_plafond/majoration_plafond_couple.yaml) |

软件版本以完整 SHA 锁定。合并版 CHANGELOG 的 #2218 标题仍标 158.0.1，同一快照的 `setup.py` 标 159.0.0。复核以两提交的代码为准。PR 于 2023-12-11 提出，合并日与其回算的首个权利月相隔数月。[变更说明](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/CHANGELOG.md#L3-L14) · [两提交比较](https://github.com/openfisca/openfisca-france/compare/c3ddd91f011a7739ce6a736506217d70d9ebc5da...c29e88ec7b1878fe09342c73fc7652f3e6ee50d0) · [合并讨论](https://github.com/openfisca/openfisca-france/pull/2218)

## 已有审查材料

- **U1 · 问题记录。** #2217 的提报者以无子女夫妻例指出个人资源与夫妻上限的组合，并区分新申请人与既有受益人。讨论涉及用外部标志或逐月历史判定资格。提报者最初提到的十年期限未作为本案依据，期限和永久退出按 L2 处理。[问题及示例](https://github.com/openfisca/openfisca-france/issues/2217) · [历史判定讨论](https://github.com/openfisca/openfisca-france/issues/2217#issuecomment-1849543869) · [外部标志的用途](https://github.com/openfisca/openfisca-france/issues/2217#issuecomment-1864056269)
- **U2 · 代码审查。** PR 讨论了保留旧夫妻加成参数、分离资源公式，以及如何说明在何时使用旧参数。合并结果可直接定位到 V1 的选择分支。[审查讨论](https://github.com/openfisca/openfisca-france/pull/2218#discussion_r1425407573) · [项目说明](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/README.md)
- **T1 · 上游回归示例。** `aah_couple.yaml` 的 2023-11 双人案例，V0 的 `aah_base` 期望为 [767.85, 971.37]，V1 为 [0, 971.37] 欧元，V1 还期望保留标志为 false。绝对容差 1 欧元。2023-08 的改革前对照在两版均列 [767.85, 374.84]。这些数字是仓库所列期望。本阶段只读文件，且十一月样例的双申请人家庭与本任务的十月个人审核范围有别。[旧测试](https://github.com/openfisca/openfisca-france/blob/c3ddd91f011a7739ce6a736506217d70d9ebc5da/tests/formulas/aah/aah_couple.yaml#L137-L189) · [新测试](https://github.com/openfisca/openfisca-france/blob/c29e88ec7b1878fe09342c73fc7652f3e6ee50d0/tests/formulas/aah/aah_couple.yaml#L137-L190)
