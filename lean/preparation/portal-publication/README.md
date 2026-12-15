# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Existence of the normalized limit for maximum few-distance sets

## Original statement

    For each fixed positive integer $s$, does the real limit $\lim_{d\to\infty} g(s;d)/d^s$ exist?

## Source or original work

    Paul Erdős, On Some Problems of Elementary and Combinatorial Geometry, Section 3, printed page 105 (1975), in the paragraph crediting L. M. Kelly.

## Definitions and assumptions

    For positive integers $s$ and $d$, let $g(s;d)$ be the maximum cardinality of a finite point set in $\mathbb{R}^d$ with at most $s$ distinct Euclidean distances between pairs of distinct points.

## Source attribution

Authors: Paul Erdős

Location: Section 3, printed page 105, opening paragraph on Kelly’s few-distance problem, the limit sentence.

L. M. Kelly raised the extremal few-distance question discussed by Erdős, who explicitly suggested the normalized limit. Bannai, Bannai and Stanton and Blokhuis supplied bounds which, together with the fixed-weight vector construction, determine the limit.

Previous manuscript commit: `aefd896f244e801c2dd0089b71ac94933a1cc37b`

## 中文题名

最大少距离点集基数的归一化极限是否存在

## 中文题面

对每个固定正整数 $s$，实数极限 $\lim_{d\to\infty} g(s;d)/d^s$ 是否存在？

## 中文假设

对正整数 $s$ 和 $d$，令 $g(s;d)$ 为 $\mathbb{R}^d$ 中不同点之间的欧氏距离至多有 $s$ 种的有限点集的最大基数。

## 中文来源说明

Paul Erdős，《初等与组合几何中的一些问题》，1975 年，第 3 节，印刷第 105 页，归功于 L. M. Kelly 的一段。

## Mathematical value

The target expresses the large-dimension limit for a fixed distance count while requiring attainment of the extremum.

## 中文价值说明

命题固定允许的距离种数，并要求极值确能达到，以刻画维数趋于无穷时的归一化极限。
