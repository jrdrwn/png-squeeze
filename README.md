# png-squeeze

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/jrdrwn/png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/jrdrwn/png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

A lossless PNG squeezer for 1280×720 screenshots. It decodes each input to raw RGBA, picks the cheapest exact representation (palette, grey, grey+alpha, RGB or RGBA), tries several per-row filter policies and re-deflates the best at zlib level 9, and — when it helps — a hand-written optimal-parse DEFLATE encoder, kept only when it beats zlib and inflates back to exactly the same bytes. Pure Node built-ins, deterministic, every pixel exact.

## Run it

```sh
node main.ts [inputDir] [outputDir]
```

Defaults are `/input` and `/output`. Each instance is read from `<input>/<id>/image.png` and written to `<output>/<id>/image.png`.
