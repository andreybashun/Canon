# Закреплённые зависимости

Three.js r180 (npm 0.180.0), MIT. Официальный [tag r180](https://github.com/mrdoob/three.js/tree/r180), annotated tag object 9e8635e2031c25859dc47ba07e72230dccb2682a, commit 0af9729d0c143a86a1d725d6e2c3ad83301f3f34. Лицензия сохранена в studio/vendor/three-r180/LICENSE.

Все четыре файла получены через GitHub fetch_file в base64 на фиксированном commit. create_blob в Canon вернул те же SHA-1 Git blob, что и исходные файлы. Это проверка тождества содержимого на уровне Git-объектов, не доказательство безопасности или квалификация инструмента. Локальная проверка на checkout и исполнение Three.js не выполнены.

| Source path | Local name (studio/vendor/three-r180/) | Git blob SHA |
| --- | --- | --- |
| build/three.module.min.js | three.module.min.js | 20d3c112761a519c7780a5ccc9f72a40937fa83b |
| build/three.core.min.js | three.core.min.js | 70c40977daa0f6e1e312c6b58e9bfe49cb5a87a4 |
| examples/jsm/controls/OrbitControls.js | OrbitControls.js | eea26706dae735dade19367026185f6e68f5cf55 |
| LICENSE | LICENSE | cf781430404b0ae0ba7d8dea3457a3515dd7c9b9 |

Проверка после checkout: `git hash-object studio/vendor/three-r180/<filename>` для каждого файла. При несовпадении не исполнять. Для OrbitControls bare import three разрешается через локальный importmap.

Playwright 1.57.0 (Apache-2.0), инструмент испытаний, не зависимость запуска приложения. Python, Node и Chromium — инструменты среды, не включены в поставку. Зафиксированы фактические версии, повтор Windows NOT_RUN. CDN не используется.
