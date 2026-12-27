import ObjectStringTransition
import Test262StringBuild

/-! String conversion observers are zero-parameter closures. Each
method is attached to one receiver, appends marker + label to the
shared log and returns its captured value. No script assertion is
consulted by property lookup or a method call. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringObserver
open Objects
open Values (Datum Text)

structure Closure where
  owner : ObjectId
  key : Key
  marker : Text
  label : Text
  value : Objects.Value
  deriving Repr, Lean.ToExpr

structure State where
  log : Text
  locals : List (String × ObjectId) := []
  bodies : List (ObjectId × Closure) := []

abbrev World := Heap State
abbrev Result := Outcome State Objects.Value

def ownMethod (h : World) (j : ObjectId) :=
  (h.extra.bodies.find? (fun p => p.1 == j)).map Prod.snd

def append (h : World) (c : Closure) : World :=
  {h with extra.log := h.extra.log ++ (c.marker ++ c.label)}

def noGetter : Calls State := fun _ _ _ h => (.typeError,h)

def lookup (h : World) (i : ObjectId) (k : Key) : Option Result := do
  let hit ← search h i k 2
  match hit.map Found.descriptor with
  | none => return (.normal .undef,h)
  | some (.data v ..) => return (.normal v,h)
  | _ => none

def callable (h : World) : Objects.Value → Bool
  | .object j => (ownMethod h j).isSome
  | _ => false

def invoke (h : World) (fn receiver : Objects.Value) (args : List Objects.Value) :
    Option Result := do
  let .object j := fn | none
  let c ← ownMethod h j
  guard (receiver = .object c.owner ∧ args = [])
  let t := append h c
  guard (Strings.allowed t.extra.log)
  return (.normal c.value,t)

def ops : Strings.Ops State :=
  ⟨StringScripts.codec,⟨lookup,callable,invoke⟩,Symbols.Constant.toPrimitive.id,fun _ _ => none⟩

inductive History : World → List Closure → World → Prop where
  | empty : History h [] h
  | cons : ownMethod h j = some c → Text.Representable (append h c).extra.log →
      History (append h c) rest t → History h (c :: rest) t

def Recorded (h t : World) := ∃ calls, History h calls t

def messages : List Closure → Text
  | [] => []
  | c :: calls => (c.marker ++ c.label) ++ messages calls

variable {h t u : World} {out : Result} {first second : List Closure}

theorem History.frame (proof : History h first t) :
    t.nodes = h.nodes ∧ t.extra.locals = h.extra.locals ∧ t.extra.bodies = h.extra.bodies ∧
    t.extra.log = h.extra.log ++ messages first := by
  induction proof with
  | empty => exact ⟨rfl,rfl,rfl,(List.append_nil _).symm⟩
  | cons _ _ _ ih =>
    obtain ⟨nodes,locals,bodies,log⟩ := ih
    refine ⟨nodes,locals,bodies,?_⟩
    rw [log,messages,← List.append_assoc];rfl

theorem History.join (a : History h first t) (b : History t second u) :
    History h (first ++ second) u := by
  induction a with
  | empty => exact b
  | cons hit ok _ ih => exact .cons hit ok (ih b)

theorem looked (ok : lookup h i k = some out) :
    Get noGetter h i k (.object i) 2 out ∧ out.2 = h := by
  obtain ⟨site,found,rest⟩ := Assign.bind_some_iff.mp ok
  rw [get_iff,Objects.get,found,Option.map_some]
  cases seen : site.map Found.descriptor with
  | none => rw [seen] at rest;cases rest;exact ⟨rfl,rfl⟩
  | some d =>
    rw [seen] at rest
    cases d with
    | data => cases rest;exact ⟨rfl,rfl⟩
    | accessor => cases rest

theorem invoked (ok : invoke h fn receiver args = some out) :
    ∃ j c, fn = .object j ∧ ownMethod h j = some c ∧ receiver = .object c.owner ∧
      args = [] ∧ out = (.normal c.value,append h c) ∧ History h [c] out.2 := by
  cases fn with
  | object j =>
    obtain ⟨c,method,next⟩ := Assign.bind_some_iff.mp ok
    by_cases valid : receiver = .object c.owner ∧ args = []
    · obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp next
      dsimp only at last
      cases allowed : Strings.allowed (append h c).extra.log with
      | true =>
        rw [allowed] at last
        cases last
        exact ⟨j,c,rfl,method,valid.1,valid.2,rfl,
          .cons method (Strings.allowed_iff.mp allowed) .empty⟩
      | false => rw [allowed] at last;cases last
    · simp only [guard,valid] at next
      cases next
  | _ => cases ok

theorem tracks : Strings.Tracks ops Recorded where
  same h := ⟨[],.empty⟩
  compose := by
    rintro _ _ _ ⟨left,a⟩ ⟨right,b⟩
    exact ⟨_,a.join b⟩
  read := by
    intro h i k out step
    exact ⟨[],(looked step).2.symm ▸ History.empty⟩
  invoke := by
    intro h f r args out step
    obtain ⟨_,_,_,_,_,_,_,hist⟩ := invoked step
    exact ⟨_,hist⟩
  regexp := by intro _ _ _ bad;cases bad

end JsProof.Test262.StringObserver
