import Syntax

/- A total JSON subset for contracts. Preserve every object member until
   duplicate checking, including keys written with ASCII escape sequences. -/
set_option backward.match.sparseCases false

namespace JsProof.Contract

inductive Json where
  | str (s : String)
  | boolean (b : Bool)
  | obj (pairs : List (String × Json))
  | arr (items : List Json)
  deriving Repr

abbrev Chars := List Char

private def bad (msg : String) : Result α := reject "invalid-contract" msg
private def skip (cs : Chars) := cs.dropWhile whitespace

private def hex (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def quoted (acc : Chars) : Chars → Result (String × Chars)
  | [] => bad "unterminated JSON string"
  | '"' :: tail => .ok (String.ofList acc.reverse, tail)
  | '\\' :: 'u' :: '0' :: '0' :: a :: b :: tail => do
    let some hi := hex a | bad "invalid Unicode escape"
    let some lo := hex b | bad "invalid Unicode escape"
    if hi ≥ 8 then bad "expected ASCII"
    quoted (Char.ofNat (hi * 16 + lo) :: acc) tail
  | '\\' :: c :: tail => do
    let some e := [('"','"'), ('\\','\\'), ('/','/'), ('b',Char.ofNat 8),
      ('f',Char.ofNat 12), ('n','\n'), ('r','\r'), ('t','\t')].lookup c
      | bad "invalid or non-ASCII JSON escape"
    quoted (e :: acc) tail
  | c :: tail => if c.toNat < 32 || c.toNat ≥ 128 || c == '\\' then bad "invalid JSON string"
    else quoted (c :: acc) tail

mutual
  private def json : Nat → Chars → Result (Json × Chars)
    | 0, _ => bad "JSON nesting limit"
    | n+1, cs => do
      match skip cs with
      | '"' :: tail =>
        let (s, tail) ← quoted [] tail
        return (.str s, tail)
      | 't' :: 'r' :: 'u' :: 'e' :: tail => return (.boolean true, tail)
      | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: tail => return (.boolean false, tail)
      | '[' :: tail =>
        match skip tail with
        | ']' :: rest => return (.arr [], rest)
        | xs => elements n [] xs
      | '{' :: tail =>
        match skip tail with
        | '}' :: rest => return (.obj [], rest)
        | xs => members n [] xs
      | _ => bad "expected an object, array, string or boolean"

  private def elements : Nat → List Json → Chars → Result (Json × Chars)
    | 0, _, _ => bad "JSON array limit"
    | n+1, acc, cs => do
      let (v, rest) ← json n cs
      match skip rest with
      | ']' :: tail => return (.arr (v :: acc).reverse, tail)
      | ',' :: tail => elements n (v :: acc) tail
      | _ => bad "expected JSON array separator"

  private def members : Nat → List (String × Json) → Chars → Result (Json × Chars)
    | 0, _, _ => bad "JSON object limit"
    | n+1, acc, cs => do
      let '"' :: ks := skip cs | bad "expected JSON key"
      let (k, rest) ← quoted [] ks
      if acc.any (·.1 == k) then reject "duplicate-key" k
      let ':' :: vs := skip rest | bad "expected colon"
      let (v, rest) ← json n vs
      match skip rest with
      | '}' :: tail => return (.obj ((k,v) :: acc).reverse, tail)
      | ',' :: tail => members n ((k,v) :: acc) tail
      | _ => bad "expected JSON object separator"
end

def parseJson (text : String) : Result Json := do
  let (root, tail) ← json (text.utf8ByteSize + 1) (bytes text)
  if !(skip tail).isEmpty then bad "trailing JSON input"
  return root

private def fields (j : Json) (keys : List String) : Result (List (String × Json)) := do
  let .obj ps := j | bad "expected an object"
  if ps.length != keys.length || !ps.all (fun p => keys.contains p.1) then
    bad ("expected exactly the fields " ++ String.intercalate ", " keys)
  return ps

private def field (ps : List (String × Json)) (k : String) : Result Json := do
  let some v := ps.lookup k | bad ("missing " ++ k)
  return v

private def stringField (ps : List (String × Json)) (k : String) : Result String := do
  let .str v ← field ps k | bad ("expected string at " ++ k)
  return v

structure Entry where
  name : String
  args : List (String × Kind)
  pre : Json
  post : Json
  deriving Repr

private def entry (j : Json) : Result Entry := do
  let ps ← fields j ["name", "args", "pre", "post"]
  let name ← stringField ps "name"
  if !identifier name then bad "invalid function name"
  let .obj args ← field ps "args" | bad "expected argument object"
  let domain ← args.mapM fun (k,v) => do
    match v with
    | .str "bigint" => pure (k, Kind.bigint)
    | .str "boolean" => pure (k, Kind.boolean)
    | _ => bad "unknown argument type"
  return ⟨name, domain, ← field ps "pre", ← field ps "post"⟩

def parseAll (file text : String) : Result (List Entry) := do
  let ps ← fields (← parseJson text) ["schema", "module", "mode", "functions"]
  if (← stringField ps "schema") != "js-lean.contract/1" then bad "unknown contract schema"
  if (← stringField ps "mode") != "strict-module" then bad "expected strict-module"
  if (← stringField ps "module") != file then reject "module-mismatch" "wrong module name"
  let .arr entries ← field ps "functions" | bad "expected functions array"
  let contracts ← entries.mapM entry
  if (contracts.map Entry.name).eraseDups.length != contracts.length then
    reject "duplicate-contract" "duplicate function contract"
  return contracts

-- The declaration fixes parameter order. Object member order has no semantics.
private def formula (params : List (String × Kind)) : Nat → Json → Result (Formula × Kind)
  | 0, _ => bad "formula nesting limit"
  | _+1, .boolean b => .ok (.lit (.boolean b), .boolean)
  | _+1, .str s => do
    if let '$' :: cs := bytes s then
      let name := String.ofList cs
      let some ty := params.lookup name | reject "unbound-argument" name
      return (.arg ((params.map Prod.fst).idxOf name), ty)
    let some i := signedBigInt (bytes s) | bad "expected BigInt or argument reference"
    return (.lit (.big i), .bigint)
  | n+1, .arr [.str op, a, b] => do
    let (x, tx) ← formula params n a
    let (y, ty) ← formula params n b
    if op == "ne" then return (.ne x y, .boolean)
    if tx != .bigint || ty != .bigint then bad "expected two BigInt operands"
    match op with
    | "add" => return (.add x y, .bigint)
    | "sub" => return (.sub x y, .bigint)
    | "mul" => return (.mul x y, .bigint)
    | "truncDiv" => return (.truncDiv x y, .bigint)
    | _ => bad "unknown operation"
  | n+1, .arr [.str "if", p, a, b] => do
    let (c, tc) ← formula params n p
    let (x, tx) ← formula params n a
    let (y, ty) ← formula params n b
    if tc != .boolean || tx != ty then bad "ill-typed conditional"
    return (.ite c x y, tx)
  | _, _ => bad "unknown formula"

private def attach (contracts : List Entry) (d : Decl) : Result Function := do
  let some e := contracts.find? (·.name == d.name) | reject "missing-contract" d.name d.offset
  if e.args.length != d.params.length then reject "argument-mismatch" d.name d.offset
  let params ← d.params.mapM fun k => do
    let some ty := e.args.lookup k | reject "argument-mismatch" k d.offset
    return (k, ty)
  let (pre, .boolean) ← formula params 128 e.pre | bad "pre must be boolean"
  let post ← match e.post with
    | .obj [("return", x)] => do pure (Post.ret (← formula params 128 x).1)
    | .obj [("throw", .str "RangeError")] => pure Post.rangeError
    | _ => bad "expected exactly return or throw RangeError"
  return ⟨d, params.map Prod.snd, pre, post⟩

def link (ds : List Decl) (specs : List Entry) : Result Program := do
  let p ← ds.mapM (attach specs)
  if ds.length != specs.length then reject "extra-contract" "undeclared function in contract"
  return p

end JsProof.Contract
