# Решения участников VeHa 2026: «Стрибог»

[Условие задачи № 1][statement] · [Шаблон][template] · [Репозиторий][source]

Решения сдали **13 команд**.

| Команда | Решение | Версий | Материалы об ИИ |
| --- | --- | ---: | --- |
| [7a-laTa_306][] | [Task.v][s1] | [1][e3d7316] | [Запрос][a1] |
| [ADVance][] | [Task.v][s2] | [1][9b38b58] | [Запросы][a2] |
| [AstraVerifier][] | [Task.v][s3] | [1][60f5387] | [Запросы][a3] |
| [Blank][] | [Task.v][s4] | [1][94bc9bb] | — |
| [Cache-Invalidation][] | [Task.v][s5] | [16][h5] | [Отчёт][a5] · [Логи][a5b] |
| [Colorful-socks-team][] | [Task.v][s6] | [1][5c3886f] | [Отчёт (PDF)][a6] |
| [div-m][] | [Task.v][s7] | [1][e7517cb] | [Отчёт][a7] |
| [Dualify @ Innopolis][] | [Task.v][s8] | [3][h8] | [Отчёт][a8] |
| [ISPiranty][] | [Task.v][s9] | [1][885349a] | — |
| [LemmaLlamas][] | [Task.v][s10] | [1][d6467b1] | [Диалог][a10] |
| [Pupupuu][] | [Task.v][s11] | [1][ed90f53] | [Отчёт][a11] |
| [qed-crew][] | [Task.v][s12] | [7][h12] | — |
| [Rome][] | [Task.v][s13] | [6][h13] | [Логи][a13] |

## История `Task.v`

У четырёх команд сохранилось несколько версий `Task.v`, у остальных девяти —
по одной.

### Cache-Invalidation

| Дата (МСК) | Коммит | Файл | Сообщение коммита |
| --- | --- | --- | --- |
| 16.12 20:57 | [b4d9578][] | [Task.v][c1] | [ init ] Add Rocq tasks |
| 17.12 11:43 | [ca96f62][] | [Task.v][c2] | Human [Rocq/01] sketch of H512 definition<br><br>Not quite right yet, the padding is missing. |
| 17.12 11:46 | [bc7de07][] | [Task.v][c3] | Human [Rocq/02a] compression function collision example |
| 17.12 11:48 | [dcec62d][] | [Task.v][c4] | AI [Rocq/02a] speed up the proof<br><br>It used to take a very long while to check. |
| 17.12 12:10 | [d48b004][] | [Task.v][c5] | Human [Rocq/01] proper padding per GOST |
| 17.12 12:10 | [04ee7d9][] | [Task.v][c6] | AI [Rocq/01] examples from GOST<br><br>Bring the examples to check the implementation against. |
| 17.12 21:08 | [43dc460][] | [Task.v][c7] | Human [Rocq/02b] sketch of the collision-searching function.<br><br>Not quite complete, as some functions are `Admitted` for now. |
| 17.12 22:50 | [066ae85][] | [Task.v][c8] | Human [Rocq/03] lemmas about specific ways to find collisions<br><br>Still need putting together for the final theorem |
| 17.12 23:46 | [79191d5][] | [Task.v][c9] | Human [Rocq/03] basically the main proof but in a more convenient form.<br><br>Now need to connect to this to the desired statement, and dispose of all<br>the `Admitted` obligations. |
| 18.12 00:40 | [0183f31][] | [Task.v][c10] | Human [Rocq/03] the main proof<br><br>Now only technical lemmas remain. |
| 18.12 01:07 | [2141f3e][] | [Task.v][c11] | Human [Rocq/02b] fill in some lemmas<br><br>Only decidable equality for V512 remains here. |
| 18.12 21:58 | [00c3b22][] | [Task.v][c12] | Human [Rocq/03] proof of extensional equality lemma for H512_state |
| 19.12 12:18 | [ec10240][] | [Task.v][c13] | Human [Rocq/2a] sketch of V512_dec_eq defintion<br><br>Short of the proof handling for x = y case. |
| 19.12 12:23 | [41338c4][] | [Task.v][c14] | AI [Rocq/02b] complete the proof-handling in `V512_dec_eq` |
| 19.12 13:13 | [cd2e57b][] | [Task.v][c15] | Human [Rocq/03] complete proof of `add_cancel_right` |
| 19.12 18:42 | [a48602e][] | [Task.v][c16] | AI [Rocq/03] complete inj and length equality lemmas for split_blocks |

### Dualify @ Innopolis

| Дата (МСК) | Коммит | Файл | Сообщение коммита |
| --- | --- | --- | --- |
| 19.12 19:57 | [7db6ee8][] | [Task.v][d1] | solved task 3 + task 7 |
| 19.12 20:03 | [dd524dd][] | [Task.v][d2] | update readme |
| 19.12 20:38 | [dcf6e81][] | [Task.v][d3] | send updated task1, before was skipped in push :( |

### qed-crew

| Дата (МСК) | Коммит | Файл | Сообщение коммита |
| --- | --- | --- | --- |
| 17.12 20:56 | [1efe7da][] | [Task.v][q1] | initial commit |
| 17.12 21:37 | [a0b1f1a][] | [Task.v][q2] | solve 2a |
| 18.12 00:00 | [42fcd1b][] | [Task.v][q3] | fix g_collision proof |
| 18.12 00:31 | [47abc50][] | [Task.v][q4] | extraction |
| 18.12 00:48 | [8b4891a][] | [Task.v][q5] | compute trace |
| 18.12 02:58 | [8c41dd7][] | [Task.v][q6] | prove |
| 18.12 17:12 | [285e621][] | [Task.v][q7] | complete proof |

### Rome

| Дата (МСК) | Коммит | Файл | Сообщение коммита |
| --- | --- | --- | --- |
| 17.12 14:43 | [9b46c11][] | [Task.v][r1] | chore(task1): add starter files |
| 17.12 14:48 | [e5a7bed][] | [Task.v][r2] | feat(task1): implement Streebog-512 hash function |
| 17.12 22:21 | [94fcbed][] | [Task.v][r3] | feat(task1): prove variable-N collision and implement collision reduction |
| 18.12 08:48 | [22cc4b4][] | [Task.v][r4] | feat(task1): prove correctness of collision reduction |
| 18.12 12:42 | [e3b956b][] | [Task.v][r5] | perf(task1): optimize block processing and collision reduction |
| 19.12 12:59 | [b340750][] | [Task.v][r6] | refactor(task1): extract V512_ext lemma and improve proof readability |

[statement]: ../README.md
[template]: ../Task.v
[source]: https://github.com/VeHaContest/VeHa2026/tree/9ac015a5f2df3783716a567346976431cadb01ec

[7a-laTa_306]: ./7a-laTa_306/
[s1]: ./7a-laTa_306/Task.v
[e3d7316]: https://github.com/VeHaContest/VeHa2026/commit/e3d7316b9d9835df0ea7a1577fdc71a531ef6e3b
[a1]: ./7a-laTa_306/task_info.txt

[ADVance]: ./ADVance/
[s2]: ./ADVance/Task.v
[9b38b58]: https://github.com/VeHaContest/VeHa2026/commit/9b38b5888aa0ce9c45ec19bdd46da65f7a95f92c
[a2]: ./ADVance/prompts.txt

[AstraVerifier]: ./AstraVerifier/
[s3]: ./AstraVerifier/Task.v
[60f5387]: https://github.com/VeHaContest/VeHa2026/commit/60f5387481d56638cc628be212f65ffe4ca5273b
[a3]: ./AstraVerifier/ai_queries.md

[Blank]: ./Blank/
[s4]: ./Blank/Task.v
[94bc9bb]: https://github.com/VeHaContest/VeHa2026/commit/94bc9bbd219787871aaebe8541479c6ee8398a52

[Cache-Invalidation]: ./Cache-Invalidation/
[s5]: ./Cache-Invalidation/Task.v
[h5]: #cache-invalidation
[a5]: ./Cache-Invalidation/AI-USE.md
[a5b]: ./Cache-Invalidation/transcripts/

[Colorful-socks-team]: ./Colorful-socks-team/
[s6]: ./Colorful-socks-team/Task.v
[5c3886f]: https://github.com/VeHaContest/VeHa2026/commit/5c3886fc814fc4efb99e147eacb665decf76e149
[a6]: ./Colorful-socks-team/comments.pdf

[div-m]: ./div-m/
[s7]: ./div-m/Task.v
[e7517cb]: https://github.com/VeHaContest/VeHa2026/commit/e7517cbd603f133580ef38fd58e67f80f0475ced
[a7]: ./div-m/log.md

[Dualify @ Innopolis]: ./Dualify-at-Innopolis-/
[s8]: ./Dualify-at-Innopolis-/solution/Task.v
[h8]: #dualify--innopolis
[a8]: ./Dualify-at-Innopolis-/solution/AI.txt

[ISPiranty]: ./ISPiranty/
[s9]: ./ISPiranty/Task.v
[885349a]: https://github.com/VeHaContest/VeHa2026/commit/885349a5f5b018bc6d05ab0e19f34685d1efb873

[LemmaLlamas]: ./LemmaLlamas/
[s10]: ./LemmaLlamas/Task.v
[d6467b1]: https://github.com/VeHaContest/VeHa2026/commit/d6467b15c71beecfda8661b3603536e3bec9a414
[a10]: ./LemmaLlamas/llm-logs/dialog.md

[Pupupuu]: ./Pupupuu/
[s11]: ./Pupupuu/Task.v
[ed90f53]: https://github.com/VeHaContest/VeHa2026/commit/ed90f53248cf64cf992794f48305ca4336a2b4fb
[a11]: ./Pupupuu/AI-usage.md

[qed-crew]: ./qed-crew/
[s12]: ./qed-crew/Task.v
[h12]: #qed-crew

[Rome]: ./Rome/
[s13]: ./Rome/Task.v
[h13]: #rome
[a13]: ./Rome/llm_logs/

[b4d9578]: https://github.com/VeHaContest/VeHa2026/commit/b4d95784813bd234aadbae72dc96dc0e6b989d05
[c1]: https://github.com/VeHaContest/VeHa2026/blob/b4d95784813bd234aadbae72dc96dc0e6b989d05/Veha2026-Cache-Invalidation/Rocq/Task.v
[ca96f62]: https://github.com/VeHaContest/VeHa2026/commit/ca96f626a642ed67eccf9df58fddc12285161e28
[c2]: https://github.com/VeHaContest/VeHa2026/blob/ca96f626a642ed67eccf9df58fddc12285161e28/Veha2026-Cache-Invalidation/Rocq/Task.v
[bc7de07]: https://github.com/VeHaContest/VeHa2026/commit/bc7de07dd0c4bb9ef69dccfc218bf1c1b1659957
[c3]: https://github.com/VeHaContest/VeHa2026/blob/bc7de07dd0c4bb9ef69dccfc218bf1c1b1659957/Veha2026-Cache-Invalidation/Rocq/Task.v
[dcec62d]: https://github.com/VeHaContest/VeHa2026/commit/dcec62d479867746fcfc1d3f92661c5f29033638
[c4]: https://github.com/VeHaContest/VeHa2026/blob/dcec62d479867746fcfc1d3f92661c5f29033638/Veha2026-Cache-Invalidation/Rocq/Task.v
[d48b004]: https://github.com/VeHaContest/VeHa2026/commit/d48b00407e3f8174ca07463ae354de15332a6131
[c5]: https://github.com/VeHaContest/VeHa2026/blob/d48b00407e3f8174ca07463ae354de15332a6131/Veha2026-Cache-Invalidation/Rocq/Task.v
[04ee7d9]: https://github.com/VeHaContest/VeHa2026/commit/04ee7d99348f473e50dbd6a27cbb149acd5a15a7
[c6]: https://github.com/VeHaContest/VeHa2026/blob/04ee7d99348f473e50dbd6a27cbb149acd5a15a7/Veha2026-Cache-Invalidation/Rocq/Task.v
[43dc460]: https://github.com/VeHaContest/VeHa2026/commit/43dc46058f26c014291f076329bf23922312afa9
[c7]: https://github.com/VeHaContest/VeHa2026/blob/43dc46058f26c014291f076329bf23922312afa9/Veha2026-Cache-Invalidation/Rocq/Task.v
[066ae85]: https://github.com/VeHaContest/VeHa2026/commit/066ae85fede1f6ab39fd1264f4f76e6edb2e1297
[c8]: https://github.com/VeHaContest/VeHa2026/blob/066ae85fede1f6ab39fd1264f4f76e6edb2e1297/Veha2026-Cache-Invalidation/Rocq/Task.v
[79191d5]: https://github.com/VeHaContest/VeHa2026/commit/79191d53b9a7e564eb06eb6270a9530afdc8e2e8
[c9]: https://github.com/VeHaContest/VeHa2026/blob/79191d53b9a7e564eb06eb6270a9530afdc8e2e8/Veha2026-Cache-Invalidation/Rocq/Task.v
[0183f31]: https://github.com/VeHaContest/VeHa2026/commit/0183f311d4a4321b15e4ef7b49fd59773548448e
[c10]: https://github.com/VeHaContest/VeHa2026/blob/0183f311d4a4321b15e4ef7b49fd59773548448e/Veha2026-Cache-Invalidation/Rocq/Task.v
[2141f3e]: https://github.com/VeHaContest/VeHa2026/commit/2141f3e383fdbc39d92c149ecfab70b7384476e2
[c11]: https://github.com/VeHaContest/VeHa2026/blob/2141f3e383fdbc39d92c149ecfab70b7384476e2/Veha2026-Cache-Invalidation/Rocq/Task.v
[00c3b22]: https://github.com/VeHaContest/VeHa2026/commit/00c3b22915c3994cbfd88985e60813b7a766a2e2
[c12]: https://github.com/VeHaContest/VeHa2026/blob/00c3b22915c3994cbfd88985e60813b7a766a2e2/Veha2026-Cache-Invalidation/Rocq/Task.v
[ec10240]: https://github.com/VeHaContest/VeHa2026/commit/ec102406dcca538982196e941dca98907a93bb6b
[c13]: https://github.com/VeHaContest/VeHa2026/blob/ec102406dcca538982196e941dca98907a93bb6b/Veha2026-Cache-Invalidation/Rocq/Task.v
[41338c4]: https://github.com/VeHaContest/VeHa2026/commit/41338c4afe8798ddc67287923361dd29a52b028a
[c14]: https://github.com/VeHaContest/VeHa2026/blob/41338c4afe8798ddc67287923361dd29a52b028a/Veha2026-Cache-Invalidation/Rocq/Task.v
[cd2e57b]: https://github.com/VeHaContest/VeHa2026/commit/cd2e57b787e136d750a037bbcdb72b1024be24e4
[c15]: https://github.com/VeHaContest/VeHa2026/blob/cd2e57b787e136d750a037bbcdb72b1024be24e4/Veha2026-Cache-Invalidation/Rocq/Task.v
[a48602e]: https://github.com/VeHaContest/VeHa2026/commit/a48602e87fd8890cba6d4272520180ee1c6e4297
[c16]: https://github.com/VeHaContest/VeHa2026/blob/a48602e87fd8890cba6d4272520180ee1c6e4297/Veha2026-Cache-Invalidation/Rocq/Task.v

[7db6ee8]: https://github.com/VeHaContest/VeHa2026/commit/7db6ee85f5ba1a9de464a2b2ca6bbeaca57a2928
[d1]: https://github.com/VeHaContest/VeHa2026/blob/7db6ee85f5ba1a9de464a2b2ca6bbeaca57a2928/Veha2026-Dualify-at-Innopolis-/task1/solution/Task.v
[dd524dd]: https://github.com/VeHaContest/VeHa2026/commit/dd524dde6c866e64436d18929f82711d5bd4cb46
[d2]: https://github.com/VeHaContest/VeHa2026/blob/dd524dde6c866e64436d18929f82711d5bd4cb46/Veha2026-Dualify-at-Innopolis-/task1/solution/Task.v
[dcf6e81]: https://github.com/VeHaContest/VeHa2026/commit/dcf6e81ed924bb5478e035827c90dfcfd4a61584
[d3]: https://github.com/VeHaContest/VeHa2026/blob/dcf6e81ed924bb5478e035827c90dfcfd4a61584/Veha2026-Dualify-at-Innopolis-/task1/solution/Task.v

[1efe7da]: https://github.com/VeHaContest/VeHa2026/commit/1efe7da58fc4dc5183118f3edc792946b0f9af3a
[q1]: https://github.com/VeHaContest/VeHa2026/blob/1efe7da58fc4dc5183118f3edc792946b0f9af3a/Veha2026-qed-crew/Task.v
[a0b1f1a]: https://github.com/VeHaContest/VeHa2026/commit/a0b1f1a9f6987d7b002215924ff971cff55893f3
[q2]: https://github.com/VeHaContest/VeHa2026/blob/a0b1f1a9f6987d7b002215924ff971cff55893f3/Veha2026-qed-crew/Task.v
[42fcd1b]: https://github.com/VeHaContest/VeHa2026/commit/42fcd1b17c6397a9455e327ed70eabba5ac14466
[q3]: https://github.com/VeHaContest/VeHa2026/blob/42fcd1b17c6397a9455e327ed70eabba5ac14466/Veha2026-qed-crew/Task.v
[47abc50]: https://github.com/VeHaContest/VeHa2026/commit/47abc50a1ba293690b0da5cb84e184a8efca58ae
[q4]: https://github.com/VeHaContest/VeHa2026/blob/47abc50a1ba293690b0da5cb84e184a8efca58ae/Veha2026-qed-crew/Task.v
[8b4891a]: https://github.com/VeHaContest/VeHa2026/commit/8b4891a6a3be20b39a1a15fdff33e1db06436ea5
[q5]: https://github.com/VeHaContest/VeHa2026/blob/8b4891a6a3be20b39a1a15fdff33e1db06436ea5/Veha2026-qed-crew/Task.v
[8c41dd7]: https://github.com/VeHaContest/VeHa2026/commit/8c41dd7bdfd072cb5be10ee11a7578b7beec0732
[q6]: https://github.com/VeHaContest/VeHa2026/blob/8c41dd7bdfd072cb5be10ee11a7578b7beec0732/Veha2026-qed-crew/Task.v
[285e621]: https://github.com/VeHaContest/VeHa2026/commit/285e6218211a4591688a27915a1bb860d6b8795d
[q7]: https://github.com/VeHaContest/VeHa2026/blob/285e6218211a4591688a27915a1bb860d6b8795d/Veha2026-qed-crew/Task.v

[9b46c11]: https://github.com/VeHaContest/VeHa2026/commit/9b46c11477a9bf746477f66dbe759984876a649c
[r1]: https://github.com/VeHaContest/VeHa2026/blob/9b46c11477a9bf746477f66dbe759984876a649c/Veha2026-Rome/task1/Task.v
[e5a7bed]: https://github.com/VeHaContest/VeHa2026/commit/e5a7bed2f42900692596144ef6354b4fc499d2bf
[r2]: https://github.com/VeHaContest/VeHa2026/blob/e5a7bed2f42900692596144ef6354b4fc499d2bf/Veha2026-Rome/task1/Task.v
[94fcbed]: https://github.com/VeHaContest/VeHa2026/commit/94fcbed7dd7bfa51ed6b0a4dbc6ac424478d2575
[r3]: https://github.com/VeHaContest/VeHa2026/blob/94fcbed7dd7bfa51ed6b0a4dbc6ac424478d2575/Veha2026-Rome/task1/Task.v
[22cc4b4]: https://github.com/VeHaContest/VeHa2026/commit/22cc4b441d530a208f8962fe8e2f7654a32b4cc2
[r4]: https://github.com/VeHaContest/VeHa2026/blob/22cc4b441d530a208f8962fe8e2f7654a32b4cc2/Veha2026-Rome/task1/Task.v
[e3b956b]: https://github.com/VeHaContest/VeHa2026/commit/e3b956bb0defe1f6ceb54ca7641631679bfbf8e6
[r5]: https://github.com/VeHaContest/VeHa2026/blob/e3b956bb0defe1f6ceb54ca7641631679bfbf8e6/Veha2026-Rome/task1/Task.v
[b340750]: https://github.com/VeHaContest/VeHa2026/commit/b340750c7d1bb52925220a22f4e9521106a6b31e
[r6]: https://github.com/VeHaContest/VeHa2026/blob/b340750c7d1bb52925220a22f4e9521106a6b31e/Veha2026-Rome/task1/Task.v
