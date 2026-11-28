# png-squeeze-tiny

Entry for make.fun competition `png-squeeze-01-run-20261127`: squeeze 1280x720
screenshots into the smallest lossless PNG.

## What it does

One program, `main.ts`, run as `node /bot/main.ts` on Node 22. For each
instance under `/input/<id>/image.png` it writes `/output/<id>/image.png`:

1. **Decode** the stored RGBA input and **analyse** it: opaque? grey? at most
   256 colours? a single fully-transparent colour that a `tRNS` key can stand
   for instead of an alpha channel?
2. **Screen every lossless form** the image can take (palette by count and by
   luminance; grey / grey+alpha / RGB / RGBA, with a `tRNS` key where one
   exists) and **every filter plan** (one fixed filter per row, the
   minimum-sum heuristic, the fewest-distinct-pairs heuristic, and per-row
   brute force weighed by zlib), screening each by zlib at level 6.
3. **Re-weigh the best two candidates** with the entry's own deflate and keep
   the smallest exact PNG.
4. **Deflate** with a lazy-matching LZ77 (hash chains, 32 KiB window, deep
   chain search) plus dynamic Huffman codes. Palette images also try an
   optimal-parse (shortest-path) deflate pass, and the smaller stream wins.

Deterministic: no clock, no randomness, no environment input; the same input
always writes the same bytes. Pure Node built-ins, no dependencies.

## Local run (practice set)

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT. See `LICENSE`.
