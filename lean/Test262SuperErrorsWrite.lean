import Test262SuperErrorsKey

/-!
Derive assignment execution from the captured super base, an unchanged
string key and the OrdinarySet result. Strictness affects the completion,
never the receiver or the Boolean result of OrdinarySet.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Host Scope Name)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Executes)

def assign (s : Scope) (n : Name) (v : V) :=
  SuperRef.assignment plain s.strict s.home s.receiver n.index (constant v)

def set (s : Scope) (n : Name) (v : V) (h : World) : Option (Bool × World) := do
  let o ← h.node s.home
  let some parent := o.prototype | none
  let (.normal ok,t) ← Objects.set plain.calls h parent (.string n.text) v (.object s.self)
    h.nodes.length | none
  return (ok,t)

def Written (s : Scope) (n : Name) (v : V) (h : World) (ok : Bool) (t : World) :=
  ∃ o parent, h.node s.home = some o ∧ o.prototype = some parent ∧
    Objects.Set plain.calls h parent (.string n.text) v (.object s.self) h.nodes.length
      (.normal ok,t)

variable {s : Scope} {n : Name} {v : V} {h t : World} {ok : Bool}

theorem set_iff : set s n v h = some (ok,t) ↔ Written s n v h ok t := by
  constructor
  · intro eq
    obtain ⟨o,home,rest⟩ := unpack eq
    cases proto : o.prototype with
    | none => rw [proto] at rest; cases rest
    | some parent =>
      rw [proto] at rest
      obtain ⟨⟨tag,_⟩,out,done⟩ := unpack rest
      cases tag <;> cases done
      exact ⟨o,parent,home,proto,Objects.set_iff.mpr out⟩
  · rintro ⟨o,parent,home,proto,out⟩
    rw [set,home]
    dsimp only [Bind.bind,Option.bind]
    rw [proto]
    dsimp only
    rw [Objects.set_iff.mp out];rfl

def completion (mode ok : Bool) (v : V) : Objects.Completion V :=
  if !ok && mode then .typeError else .normal v

theorem Written.executed (eq : Written s n v h ok t) :
    Executes (assign s n v) h (completion s.strict ok v,t) := by
  obtain ⟨o,parent,node,proto,write⟩ := eq
  let ref : SuperRef.Pending :=
    ⟨.object parent,.primitive (.text n.text),.object s.self⟩
  have lhs : (assign s n v).resolve h = some (.normal ref,h) :=
    (SuperRef.resolved (home := s.home) (receiver := s.receiver) (index := n.index) (h := h) (ref := ref)).mpr ⟨h,o,rfl,rfl,node,by rw [proto];rfl⟩
  have put : (assign s n v).write h ref v =
      some (Objects.Compound.setResult s.strict (.normal ok,t)) :=
    (SuperRef.put_iff (ops := plain) (strict := s.strict) (h := h) (ref := ref) (v := v)).mpr (.normal (coerce_object h parent)
      (.normal rfl ⟨_,write,rfl⟩))
  refine .normal lhs (.normal (x := v) (t := h) rfl ?_)
  unfold completion
  by_cases bad : (!ok && s.strict) = true
  · rw [ite_eq_left bad]
    unfold Objects.Compound.setResult at put
    dsimp only at put
    rw [ite_eq_left bad] at put
    exact .failed put
  · rw [ite_eq_right bad]
    unfold Objects.Compound.setResult at put
    dsimp only at put
    rw [ite_eq_right bad] at put
    exact .normal put rfl

theorem Written.silent (eq : Written s n v h false t) (sloppy : s.strict = false) :
    Executes (assign s n v) h (.normal v,t) := by
  have actual := eq.executed
  rw [sloppy] at actual
  exact actual

theorem Written.throws (eq : Written s n v h false t) (strict : s.strict = true) :
    Executes (assign s n v) h (.typeError,t) := by
  have actual := eq.executed
  rw [strict] at actual
  exact actual
end JsProof.Test262.SuperErrors
