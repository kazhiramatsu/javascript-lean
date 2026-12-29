import Test262BufferConversionsPairs

/-!
The adapter and selectors extract small spelling proposals. The kernel theorem is about the actual reconstructed source and does not require trusting the extractor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

namespace Read

/-- A hint, never an oracle. A successful parse requires the exact
re-rendering of every statement, label, comment and line terminator. -/
def split (s : String) :=
  let append := fun (st : List String × String) (c : Char) =>
    if c = '\n' then (st.2::st.1,"") else (st.1,st.2.push c)
  let t := (bytes s).foldl append ([],"")
  (t.2::t.1).reverse

def number : List Char → Nat → Option Nat
  | [],n => some n
  | c::cs,n =>
    if '0' ≤ c ∧ c ≤ '9' then number cs (10*n+(c.toNat-48))
    else none

def sign : List Char → Bool × List Char
  | '-'::tail => (true,tail)
  | cs => (false,cs)

def integer (cs : List Char) : Option Int := do
  let (neg,ds) := sign cs
  let n ← number ds 0
  pure (if neg then -Int.ofNat n else Int.ofNat n)

def atom (cs : List Char) : Option Atom := do
  match cs with
  | '"'::inside =>
    let '"'::rev := inside.reverse | none
    pure (.text (String.ofList rev.reverse))
  | _ =>
    match String.ofList cs with
    | "null" => pure .nil
    | "false" => pure (.flag false)
    | "true" => pure (.flag true)
    | "NaN" => pure .nan
    | "Infinity" => pure (.infinity false)
    | "-Infinity" => pure (.infinity true)
    | _ =>
      let (neg,ds) := sign cs
      let whole := ds.takeWhile (· != '.')
      let n ← number whole 0
      match ds.drop whole.length with
      | [] => pure (.decimal neg n none)
      | ['.',d] => pure (.decimal neg n (some (← number [d] 0)))
      | _ => none

def headings : List Heading := [.direct,.fractions,.negatives,.coerced,.nan,.clamped]

def entry (pending : Option Heading) (line : String) : Option Entry := do
  let ' '::' '::'['::cs := bytes line | none
  let raw := cs.takeWhile (· != ',')
  let ','::' '::rest := cs.drop raw.length | none
  let expected := rest.takeWhile (· != ']')
  let note := (rest.drop expected.length).contains '/'
  pure ⟨pending,⟨← atom raw,← integer expected⟩,note⟩

def rows (f : Family) : List String → Option Heading → List Entry → Option Program
  | [],_,_ => none
  | "];"::_,none,reversed => some ⟨f,reversed.reverse⟩
  | line::lines,pending,reversed =>
    match headings.find? (fun h => Emit.heading f h == line) with
    | some label => rows f lines (some label) reversed
    | none =>
      match entry pending line with
      | some e => rows f lines none (e::reversed)
      | none => none

def locate : List String → Option Program
  | [] => none
  | "var goodInputs = ["::ls => rows .slice ls none []
  | "var goodLengths = ["::ls => rows .transfer ls none []
  | _::ls => locate ls

end Read

def read (body : String) : Option Program :=
  match Read.locate (Read.split body) with
  | none => none
  | some p => if body = render p then some p else none

theorem read_verified (ok : read body = some p) : body = render p := by
  rw [read] at ok
  split at ok
  · cases ok
  · split at ok
    next eq => cases ok; exact eq
    · cases ok

end JsProof.Test262.BufferConversions
