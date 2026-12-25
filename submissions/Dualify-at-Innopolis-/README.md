# Условная устойчивость к коллизиям хэш-функции Стрибог

[Задачи VeHa 2026](https://sites.google.com/view/veha2026/задачи) · [Материалы VeHa 2026](https://sites.google.com/view/veha2026/материалы)

## Решение

[Отчёт для жюри](REPORT.md) · [Использование ИИ](solution/AI.txt) · [Запуски GitHub Actions](https://github.com/VeHaContest/Veha2026-Dualify-at-Innopolis-/actions/workflows/task1.yml)

В [Task.v](solution/Task.v) реализованы `H512` и `find_collision`. Доказаны `g_collision` и `H512_collision_res`. Файл `Streebog.v` оставлен без изменений.

В `g_collision` счётчики могут различаться. В `H512_collision_res` обе пары входов относятся к одному `g N`. Доказательство использует ограничение из условия: длина каждого сообщения меньше 2^512 бит.

[Spec.v](solution/Spec.v) содержит вторую запись алгоритма и доказательство `H512_equiv` для всех сообщений. [Padding.v](solution/Padding.v) доказывает обратимость дополнения.

Полная проверка в Rocq 9.1.1 из корня репозитория:

```sh
bash "task1 - solved/solution/verify.sh"
```

[TestHash.v](solution/TestHash.v) сверяет хеши сообщений длиной 504 и 576 бит с [RFC 6986, раздел 10](https://www.rfc-editor.org/rfc/rfc6986#section-10). Для любого сообщения длиной ровно 512 бит `full_block` проверяет, что после полного блока обрабатывается отдельный блок дополнения. `Print Assumptions` выводит зависимости обеих теорем.

Если Rocq не установлен, из корня репозитория можно запустить проверку в Docker:

```sh
docker run --rm --platform linux/amd64 -v "$PWD:/repo:ro" -w /repo \
  rocq/rocq-prover:9.1.1 bash "task1 - solved/solution/verify.sh"
```

[Boundary.v](solution/Boundary.v) добавляет два эталона GNU Nettle и проверки разбиения для небайтовых длин.

## Локальные файлы

- `official/README.md` — [источник](https://docs.google.com/document/d/1aibo1RyQ7xWA3oFTcrWbx6xTEQiIBem-/edit?usp=share_link&ouid=102396955859213554665&rtpof=true&sd=true)
- `official/VeHa-2026-pack.zip` — [источник](https://drive.google.com/file/d/1bUfYPZ1MnWkTlWt6px4077euGJWpojNc/view?usp=sharing). Распаковано в `official/VeHa-2026-pack/`.
- `materials/README.md` — [источник](https://docs.google.com/document/d/1uwoROcwsX9e4MFr6j4kPLuRmVbJym6LR/edit)
- `materials/Intro.v` — [источник](https://drive.google.com/file/d/1OlsPtZrvgJ-zbIppxjRUkXxOjnKv4GdG/view)

## Ссылки

- [Готовый образ Rocq для VirtualBox (4,7 ГБ)](https://drive.google.com/file/d/1eNsN7vGY66fo2vwwx376qdIaLhQ_6p9Q/view)
