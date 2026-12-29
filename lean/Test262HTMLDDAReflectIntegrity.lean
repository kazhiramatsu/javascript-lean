import Test262HTMLDDAReflectDefine
import ObjectDefineProperties

/-! Descriptor errors are independent of primitive payloads. Each
later restriction is evaluated before retrying ordinary writes. The
two-property initializer uses both collection and commitment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V num)
open Properties (Fields)
open Integrity (Level ordinary)

def malformed (h : World) (arg : V) :=
  Properties.defineProperty .reflect hooks h h.nodes.length (.object target) yKey arg

theorem malformed_primitive (h : World) (v : Values.Datum) :
    malformed h (.primitive v) = some (.typeError,h) := rfl

theorem malformed_symbol (h : World) (i : SymbolId) :
    malformed h (.symbol i) = some (.typeError,h) := rfl

def IsPrimitive : V → Prop
  | .object _ => False
  | _ => True

-- Covers every primitive used by non262-Reflect-shell.js,
-- including subnormals and all local, shared and well-known symbols.
theorem primitive_list (h : World) (xs : List V)
    (primitives : ∀ x ∈ xs, IsPrimitive x) :
    ∀ x ∈ xs, malformed h x = some (.typeError,h) := by
  intro x mem
  cases x with
  | primitive v => exact malformed_primitive h v
  | symbol i => exact malformed_symbol h i
  | object _ => exact False.elim (primitives _ mem)

def rejected (h : World) (x : V) : Reply :=
  match malformed h x with
  | some (.typeError,_) => .typeError
  | _ => status false

def prevented (h : World) (attempt : V) : Option Reply := do
  let (.normal true,t) ← ordinary.prevent h target | none
  return (← write t (prop,valueField attempt)).1

def extensions (a v b : V) : Option Replies := do
  let child : Object := {prototype := some inherited}
  return [← prevented (realm plain) a,← prevented (realm child plain (row prop v)) b]

theorem prevented_history (h : World) (v : V) {r}
    (ok : prevented h v = some r) :
    ∃ t u, ordinary.prevent h target = some (.normal true,t) ∧
      Written t (prop,valueField v) r u := by
  unfold prevented at ok
  obtain ⟨⟨c,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal b =>
    cases b with
    | false => cases rest
    | true =>
      obtain ⟨⟨a,u⟩,hit,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨t,u,got,write_sound hit⟩
  | _ => cases rest

def initializePair (x y : V) : World :=
  let h := realm plain
  let (a,h) := h.allocate (literal {value := some x,enumerable := some true,configurable := some false})
  let (b,h) := h.allocate (literal {value := some y,enumerable := some false,configurable := some false})
  h.setNode attrs ((row xKey (.object a)).put yKey (.fresh (.object b)))

def paired (x y : V) : Option World := do
  let h := initializePair x y
  let (.normal _,u) ← Properties.defineProperties hooks h h.nodes.length target attrs | none
  return u

theorem paired_sound {x y h} (ok : paired x y = some h) :
    let v := initializePair x y
    ∃ result, Properties.DefinesMany hooks v v.nodes.length target attrs (.normal result,h) := by
  unfold paired at ok
  dsimp only at ok
  obtain ⟨⟨c,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal value =>
    cases rest
    exact ⟨value,Properties.defineProperties_iff.mp got⟩
  | _ => cases rest

def locked (level : Level) (h : World) : Option World := do
  let (.normal true,t) ← Integrity.run ordinary h target (.set level) | none
  return t

def protectedEdits (level : Level) (h : World) (es : List Edit) : Option Replies := do
  reports (← locked level h) es

theorem protected_history {level h es rs} (ok : protectedEdits level h es = some rs) :
    ∃ t u, Integrity.run ordinary h target (.set level) = some (.normal true,t) ∧
      History t es rs u := by
  unfold protectedEdits at ok
  obtain ⟨v,before,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,steps⟩ := reports_sound ok
  unfold locked at before
  obtain ⟨⟨c,t⟩,got,rest⟩ := Assign.bind_some_iff.mp before
  cases c with
  | normal b =>
    cases b with
    | true => cases rest; exact ⟨_,u,got,steps⟩
    | false => cases rest
  | _ => cases rest

def freeze (v : V) (edits : List Edit) :=
  protectedEdits .frozen (realm (row prop v)) edits

def configure (v : V) (cfg : Bool) :=
  freeze v [(prop,{configurable := some cfg})]

def enumerate (x y : V) (a b : Bool) : Option Replies := do
  protectedEdits .frozen (← paired x y)
    [(xKey,{enumerable := some a}),(yKey,{enumerable := some b})]

def exchange (x y : V) :=
  let o := (row xKey x).put yKey (.accessor (some fnB) none true true)
  protectedEdits .sealed (realm o) [(xKey,getField fnA),(yKey,valueField y)]

def writable (v : V) (a b : Bool) :=
  freeze v [(prop,{writable := some a}),(prop,{writable := some b})]

def numeric (v x y : V) := freeze v [(prop,valueField x),(prop,valueField y)]

def accessors : Fields :=
  {getter := some (some fnA),setter := some (some fnB),configurable := some false}

def functions (a b c d : ObjectId) : Option Replies := do
  let h := realm plain (literal accessors)
  let (.normal _,t) ← Properties.defineProperty .object hooks h h.nodes.length
    (.object target) prop (.object attrs) | none
  reports t [(prop,getField a),(prop,getField b),(prop,setField c),(prop,setField d)]

end JsProof.Test262.HTMLDDAReflect
