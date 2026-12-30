import Test262TemporalMonthCapPackets

/-!
Match declarations and uses. The two-loop cases must use distinct
bindings in the specified order. A tuple with a default cannot silently
change to a missing field in a loop without a default.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take arrow string)
open TemporalMerge.Parser (monthCode unsigned)

inductive Part where
  | calendar (s : Civil.System)
  | table (k : Kind) (xs : List Entry)
  | loop (k : Kind)
  deriving Lean.ToExpr

def kinds : List (Kind × Nat) := [
  (.regular,30),(.pairs true,30),(.pairs false,30),(.lunar,30),
  (.group 29,29),(.group 30,30),(.group 31,31)]

def step (ts : Tokens) : Option (Part × Tokens) := do
  if let some (s,t) := calendar ts then return (.calendar s,t)
  if let some (k,t) := western ts then return (.loop k,t)
  if let some t := extra ts then return (.loop .extra,t)
  for flag in [false,true] do
    if let some t := leap flag ts then return (.loop (.leap flag),t)
  if let some (xs,t) := table (.leap false) ts then return (.table (.leap false) xs,t)
  for (k,d) in kinds do
    if let some (xs,t) := table k ts then return (.table k xs,t)
    if let some t := regular k d ts then return (.loop k,t)
  none

def series : Nat → Tokens → Option (List Part)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← step ts
    return a::(← series n t)

def assemble : List Part → Option Program
  | [.calendar s,.loop (.western y)] => some ⟨s,[⟨.western y,isoEntries⟩]⟩
  | [.calendar s,.table .regular xs,.loop .regular,.loop .extra] =>
    some ⟨s,[⟨.regular,xs⟩,⟨.extra,[⟨⟨13,false⟩,some 1971⟩]⟩]⟩
  | [.calendar s,.table (.group 31) xs,.loop (.group 31),.table (.group 30) ys,.loop (.group 30)] =>
    some ⟨s,[⟨.group 31,xs⟩,⟨.group 30,ys⟩]⟩
  | [.calendar s,.table (.pairs true) xs,.loop (.pairs true),.table (.group 29) ys,.loop (.group 29)] =>
    some ⟨s,[⟨.pairs true,xs⟩,⟨.group 29,ys⟩]⟩
  | [.calendar s,.table (.pairs false) xs,.loop (.pairs false)] => some ⟨s,[⟨.pairs false,xs⟩]⟩
  | [.calendar s,.table .lunar xs,.loop .lunar] => some ⟨s,[⟨.lunar,xs⟩]⟩
  | [.table (.leap false) xs,.calendar s,.loop (.leap flag)] => some ⟨s,[⟨.leap flag,xs⟩]⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  assemble (← series 5 ts)

end JsProof.Test262.TemporalMonthCap
