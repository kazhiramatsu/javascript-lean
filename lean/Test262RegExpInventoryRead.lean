import Test262RegExpInventoryRun

/-! The local parser accepts a dense list of RegExp getters and
a nonempty sequence of Boolean checks on the current descriptor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpInventory
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open IntrinsicOwn (Part Fresh Reads getOwnDescriptor)
open RegExpFlags (Flag)
open RegExpLiveCursor (safe)
open StringFlags (prototype reading)
open RegExpMatch (resolve Resolved resolved)
abbrev lexAll := RegExpArrowScan.lexAll

def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def entries : Nat → Reader (List Target)
  | _,.rb :: ts => some ([],ts)
  | _,.text n :: .rb :: ts => do return ([← target n],ts)
  | fuel+1,.text n :: .comma :: ts => do
    let (xs,ts) ← entries fuel ts
    return ((← target n) :: xs,ts)
  | _,_ => none

def member (k : Key) :=
  [Part.getter,.setter,.writable,.value,.enumerable,.configurable].find? fun p => decide (p.key = k)

def condition (d : String) : Reader Probe
  | .word n :: .dot :: .word k :: .comma :: .word b :: .rp :: .semi :: ts => do
    guard (n = d)
    let part ← member (PrimitiveHome.key k)
    guard (part = .enumerable ∨ part = .configurable)
    return (.read part (← boolean b),ts)
  | .text k :: .word "in" :: .word n :: .comma :: .word b :: .rp :: .semi :: ts => do
    guard (n = d)
    return (.inside (← member (.string k)) (← boolean b),ts)
  | _ => none

def probes (n : String) : Nat → Tokens → Option (List Probe)
  | _,[.rc] => some []
  | fuel+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (a,rest) ← condition n ts
    return a :: (← probes n fuel rest)
  | _,_ => none

def fresh (xs : List String) := safe ("NaN" :: "Infinity" :: "globalThis" :: xs)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var" :: .word list :: .gt :: .lb :: ts := ts.map Lex.Token.kind | none
  let (xs,.semi :: .word "for" :: .lp :: .word "var" :: .word current :: .word "of" ::
    .word array :: .rp :: .lc :: .word "var" :: .word d :: .gt :: .word "Object" ::
    .dot :: .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .dot ::
    .word "prototype" :: .comma :: .word k :: .rp :: .semi :: ts) ← entries 24 ts | none
  guard (fresh [] list && fresh [list] current && fresh [list,current] d &&
    !xs.isEmpty && list == array && current == k)
  let ps ← probes d 16 ts
  guard (!ps.isEmpty)
  return ⟨xs,ps⟩

end JsProof.Test262.RegExpInventory
