import Test262RegExpBufferTableLoop

/-! Bind a dense table and its exact loop syntax. Every index and
field position is read from the program. Single and nested loops have
different initializer forms. Neither body can mutate the table. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferTable
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)

open RegExpBufferQuantifier (header)

def entries : Kinds → Option (Table × Kinds)
  | .lb :: .text s :: .comma :: .text desc :: .rb :: .rb :: .semi :: t
  | .lb :: .text s :: .comma :: .text desc :: .rb :: .comma :: .rb :: .semi :: t =>
    some ([(s,desc)],t)
  | .lb :: .text s :: .comma :: .text desc :: .rb :: .comma :: t => do
    let (xs,rest) ← entries t
    return ((s,desc) :: xs,rest)
  | _ => none

def cell (index : String) (field : Nat) : Kinds → Option Kinds
  | .word "terminators" :: .lb :: .word i :: .rb :: .lb :: .decimal k :: .rb :: t =>
    if i == index && field = k then some t else none
  | _ => none

def column (both : Bool) (field : Nat) (ts : Kinds) : Option Kinds := do
  let t ← cell "i" field ts
  if both then
    let .sign false :: xs := t | none
    cell "j" field xs
  else some t

def declarations (both : Bool) : Kinds → Option Kinds
  | .word "var" :: .word "lts" :: .gt :: t => do
    let .comma :: .word "desc" :: .gt :: xs ← column both 0 t | none
    let .semi :: rest ← column both 1 xs | none
    return rest
  | _ => none

def braces : Nat → Kinds → Option (Cases × Kinds)
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← query ts
    match t with
    | .rc :: rest => some ([q],rest)
    | xs => do
      let (qs,endTokens) ← braces n xs
      return (q :: qs,endTokens)

def iterations (ts : Kinds) : Option (Block × Kinds) := do
  let t ← header "i" "terminators" ts
  match t with
  | .word "for" :: _ => do
    let t ← header "j" "terminators" t
    let .word "var" :: .word "expected" :: .gt :: .word "lts" :: .equal true false ::
        .text criterion :: .semi :: t ← declarations true t | none
    let (questions,.rc :: rest) ← braces 24 t | none
    return (.pairs criterion questions,rest)
  | _ => do
    let (questions,rest) ← braces 24 (← declarations false t)
    return (.each questions,rest)

def block : Kinds → Option (Block × Kinds)
  | .word "var" :: .word "terminators" :: .gt :: .lb :: t => do
    let (data,rest) ← entries t
    return (.declare data,rest)
  | .word "for" :: t => iterations (.word "for" :: t)
  | ts => (query ts).map fun q => (.single q.1,q.2)

abbrev Program := List Block

def many : Nat → Kinds → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← block ts
    return q :: (← many n t)

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← many ts.length (ts.map Lex.Token.kind)
  match p with
  | [] | [.declare _] => none
  | _ => some p

def execute (a : Anchor) : Scope → Program → Option Scope
  | state,[] => some state
  | state,b :: bs => do execute a (← step a state b) bs

inductive Verified (a : Anchor) : Scope → Program → Scope → Prop where
  | done : Verified a x [] x
  | next : Step a x b y → Verified a y bs z → Verified a x (b :: bs) z

theorem verified {a state p t} (ok : execute a state p = some t) : Verified a state p t := by
  induction p generalizing state with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    rw [execute] at ok
    obtain ⟨_,x,y⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped x) (ih y)

theorem Verified.append (first : Verified a x p y) (second : Verified a y q z) :
    Verified a x (p ++ q) z := by
  induction first with
  | done => exact second
  | next head _ ih => exact .next head (ih second)

def check (a : Anchor) (p : Program) := (execute a none p).isSome

end JsProof.Test262.RegExpBufferTable
