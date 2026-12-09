Fresh callbacks supplied at known local call sites can still be normalised
when their runtime arities differ.

  $ . ./setup.sh
  $ cat > dune-project <<'EOF'
  > (lang dune 3.13)
  > (using melange 0.1)
  > EOF
  $ cat > dune <<'EOF'
  > (melange.emit
  >  (target out)
  >  (emit_stdlib false)
  >  (libraries melange.js)
  >  (module_systems (commonjs js) (esm mjs)))
  > EOF
  $ cat > input.ml <<'EOF'
  > let result =
  >   let stage_count = ref 0 in
  >   let rec fold f acc = function
  >     | [] -> acc
  >     | x :: rest -> fold f (f acc x) rest
  >   in
  >   let direct = fold (fun acc x -> acc + x) 0 [1; 2] in
  >   let staged =
  >     fold
  >       (fun acc ->
  >         incr stage_count;
  >         fun x -> 10 * acc + x)
  >       0 [1; 2]
  >   in
  >   [|direct; staged; !stage_count|]
  > EOF
  $ dune build @melange
  $ grep -o 'Curry\.__2(f)' _build/default/out/input.js
  Curry.__2(f)
  $ cat > check.mjs <<'EOF'
  > import assert from 'node:assert/strict';
  > const { result } = await import(process.argv[2]);
  > assert.deepEqual(result, [3, 12, 2]);
  > console.log(JSON.stringify(result));
  > EOF
  $ node check.mjs ./_build/default/out/input.js
  [3,12,2]
  $ node check.mjs ./_build/default/out/input.mjs
  [3,12,2]
