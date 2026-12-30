import Test262StringReplaceMatrixTable

/-! Three fixed loop shapes. Miss groups compile one fresh regexp for
each trial. The empty literal and grouped patterns reuse the matcher
until their inputs are exhausted. Only these locals are in scope. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

def entries := "for (let [replacementString, replacementFunction] of Object.entries(replacer)) {"

def work (miss : Bool) :=
  [entries,if miss then "for (let {string, pattern} of tests) {" else "for (let string of strings) {",
   "let a = string.replaceAll(pattern, replacementString);",
   "let b = string.replaceAll(pattern, replacementFunction);",
   "let expected = string.replace(" ++ (if miss then "RegExp(pattern, \"g\")" else "re") ++
      ", replacementString);",
   "assert.sameValue(a, expected);","assert.sameValue(b, expected);"] ++
    (if miss then ["assert.sameValue(expected, string);"] else []) ++ ["}","}"]

def reuse (src : LiteralMatrix.Source) (words : List Text) : Loop :=
  ⟨false,words.map (fun s => ⟨s,src⟩)⟩

def trials : List Query → Program → Option (Loop × Program)
  | rev,.trial s q::tail => trials (⟨s,.construct q⟩::rev) tail
  | rev,items => do
    guard (!rev.isEmpty)
    return (⟨true,rev.reverse⟩,← take (["];"] ++ work true ++ ["}"]) items)

def strings : List Text → Program → Option (Loop × Program)
  | seen,.words ss::tail => strings (seen ++ ss) tail
  | seen,items => do
    guard (!seen.isEmpty)
    let .pattern q::xs ← take ["],"] items | none
    return (reuse (.construct q) seen,← take ["},"] xs)

def grouped : Nat → List Loop → Program → Option (List Loop × Program)
  | 0,_,_ => none
  | n+1,rev,items => do
    if let some start := take ["{","strings: ["] items then
      let (g,tail) ← strings [] start
      return ← grouped n (g::rev) tail
    guard (!rev.isEmpty)
    let rest ← take (["];","for (let {strings, pattern} of tests) {",
      "let re = RegExp(pattern, \"g\");"] ++ work false ++ ["}","}"]) items
    return (rev.reverse,rest)

def group (items : Program) : Option (List Loop × Program) := do
  let body ← take ["{"] items
  if let .emptyWords ss::xs := body then
    let tail ← take (["const pattern = \"\";","const re = /(?:)/g;"] ++ work false ++ ["}"]) xs
    return ([reuse .epsilon ss],tail)
  let start ← take ["const tests = ["] body
  if let .trial .. :: _ := start then
    let (g,rest) ← trials [] start
    return ([g],rest)
  grouped 32 [] start

def groups : Nat → List Loop → Program → Option (List Loop)
  | 0,_,_ => none
  | _+1,seen,[] => if seen.isEmpty then none else some seen
  | n+1,seen,items => do
    let (more,rest) ← group items
    groups n (seen ++ more) rest

end JsProof.Test262.StringReplaceMatrix
