import Test262HTMLDDAReflectOrder
import Test262HTMLDDAReflectInvariants
import Test262HTMLDDAReflectData

/-! The checker compares only after executing each independent
sequence. The derivation retains the intermediate heap at every
helper that can affect subsequent writes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open Integrity (Level ordinary)
open GeneratorMeta (V)

def run : Action → Option Replies
  | .data a b => data a b
  | .resize xs n => resize xs n
  | .write a b v => assigned a b v
  | .attributes c e v x => viewed c e v x
  | .primitives => some [rejected (realm plain) .undef,rejected (realm plain) (.symbol 0)]
  | .extensions x p y => extensions x p y
  | .configure v b => configure v b
  | .enumerate x y a b => enumerate x y a b
  | .exchange x y => exchange x y
  | .writable v a b => writable v a b
  | .numeric v a b => numeric v a b
  | .functions a b c d => functions a b c d
  | .results xs v => results xs v
  | .claim v a x y z => claim v a x y z
  | .coercion c x y => coercion c x y

def Protected (level : Level) (h : World) (es : List Edit) (rs : Replies) :=
  ∃ t u, Integrity.run ordinary h target (.set level) = some (.normal true,t) ∧ History t es rs u

def Prevented (h : World) (a : V) (x : Reply) :=
  ∃ t u, ordinary.prevent h target = some (.normal true,t) ∧ Written t (prop,valueField a) x u

def Checked (rs : Replies) : Action → Prop
  | .data a b => Data a b rs
  | .resize xs n => Resized xs n rs
  | .write a b v => Effect a b v rs
  | .attributes c e v x => View c e v x rs
  | .primitives => rs = [.typeError,.typeError] ∧
      ∀ (h : World) (xs : List V), (∀ x ∈ xs, IsPrimitive x) →
        ∀ x ∈ xs, malformed h x = some (.typeError,h)
  | .extensions x p y =>
      ∃ a b, Prevented (realm plain) x a ∧
        Prevented (realm {prototype := some inherited} plain (row prop p)) y b ∧ rs = [a,b]
  | .configure v b => Protected .frozen (realm (row prop v))
      [(prop,{configurable := some b})] rs
  | .enumerate x y a b =>
      let h := initializePair x y
      ∃ result u,
        Properties.DefinesMany hooks h h.nodes.length target attrs (.normal result,u) ∧
        Protected .frozen u [(xKey,{enumerable := some a}),(yKey,{enumerable := some b})] rs
  | .exchange x y =>
      Protected .sealed (realm ((row xKey x).put yKey (.accessor (some fnB) none true true)))
        [(xKey,getField fnA),(yKey,valueField y)] rs
  | .writable v a b => Protected .frozen (realm (row prop v))
      [(prop,{writable := some a}),(prop,{writable := some b})] rs
  | .numeric v a b => Protected .frozen (realm (row prop v))
      [(prop,valueField a),(prop,valueField b)] rs
  | .functions a b c d =>
      let h := realm plain (literal accessors)
      ∃ result t u, Properties.defineProperty .object hooks h h.nodes.length
        (.object target) prop (.object attrs) = some (.normal result,t) ∧
        History t [(prop,getField a),(prop,getField b),(prop,setField c),(prop,setField d)] rs u
  | .results xs v =>
      (∀ o d p, let h := realm o d p
        Get noCall h hostId (GeneratorMeta.key "IsHTMLDDA") (.object hostId)
          h.nodes.length (.normal tagged,h)) ∧
      ∃ t, Repeated (realm plain) (attempts xs v) rs t
  | .claim v a x y z =>
      ∃ h t, locked .frozen (realm (row xKey v)) = some h ∧ Repeated h (claims a x y z) rs t
  | .coercion _ x y => NotReached x y ∧ rs = [.thrown x]

theorem checked {a rs} (ok : run a = some rs) : Checked rs a := by
  cases a with
  | data => exact read_data ok
  | resize => exact read_array ok
  | write => exact effect ok
  | attributes => exact view ok
  | primitives =>
    cases ok
    exact ⟨rfl,primitive_list⟩
  | extensions x p y =>
    rw [run,extensions] at ok
    obtain ⟨a,left,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,right,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨a,b,prevented_history _ _ left,prevented_history _ _ right,rfl⟩
  | configure => exact protected_history ok
  | enumerate x y a b =>
    rw [run,enumerate] at ok
    obtain ⟨u,start,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨value,defined⟩ := paired_sound start
    exact ⟨value,u,defined,protected_history rest⟩
  | exchange => exact protected_history ok
  | writable => exact protected_history ok
  | numeric => exact protected_history ok
  | functions a b c d =>
    rw [run,functions] at ok
    obtain ⟨⟨out,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal v =>
      obtain ⟨u,steps⟩ := reports_sound rest
      exact ⟨v,t,u,hit,steps⟩
    | _ => cases rest
  | results => exact ⟨published,sequence_sound ok⟩
  | claim => exact claimed ok
  | coercion first str val =>
    rw [run,exclusive] at ok
    exact ⟨conversion_first _ _,(Option.some.inj ok).symm⟩

def check (p : Program) := decide (run p.action = some p.expected)
def Verified (p : Program) := run p.action = some p.expected ∧ Checked p.expected p.action

theorem verified_iff (p : Program) : check p = true ↔ Verified p :=
  ⟨fun ok => ⟨of_decide_eq_true ok,checked (of_decide_eq_true ok)⟩,fun h => decide_eq_true h.1⟩

theorem verified {p : Program} (ok : check p = true) : Verified p := (verified_iff p).mp ok

end JsProof.Test262.HTMLDDAReflect
