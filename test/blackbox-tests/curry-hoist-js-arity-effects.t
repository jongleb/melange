Calling a JavaScript callback must not read its length before the first
iteration or keep using an arity that changed during an earlier call.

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
  > let sum f n =
  >   let acc = ref 0 in
  >   for i = 1 to n do
  >     acc := !acc + f i 10
  >   done;
  >   !acc
  > EOF
  $ dune build @melange
  $ cat > check.mjs <<'EOF'
  > import assert from 'node:assert/strict';
  > const { sum } = await import(process.argv[2]);
  > let reads = 0;
  > const observed = Object.defineProperty((a, b) => a + b, 'length', {
  >   get() {
  >     reads++;
  >     return 2;
  >   },
  > });
  > const empty = sum(observed, 0);
  > function changing(a, b) {
  >   Object.defineProperty(changing, 'length', { value: 1 });
  >   return arguments.length === 1 ? x => a + x + 100 : a + b;
  > }
  > const result = [empty, reads, sum(changing, 2)];
  > console.log(JSON.stringify(result));
  > assert.deepEqual(result, [0, 0, 123]);
  > EOF
  $ node check.mjs ./_build/default/out/input.js
  [0,0,123]
  $ node check.mjs ./_build/default/out/input.mjs
  [0,0,123]
