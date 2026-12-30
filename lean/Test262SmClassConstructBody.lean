import Test262SmClassConstructRead

/-!
Represent the unshadowed global var as an ordinary writable data slot. A successful new expression reads the actual constructor's prototype, allocates a fresh receiver, checks the optional parameter, and commits the assignment to the original global.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassConstruct
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)


abbrev cell := 14
def slot := key "called"
def global : Object :=
  {prototype:=some 0,properties:=[(slot,.data .undef true true false)]}
def initial : Store := (SmClassMembers.start.allocate global).2

theorem visible : initial.node cell = some global ∧
    global.own slot = some (.data .undef true true false) := ⟨rfl,rfl⟩

def assign (h : Store) (v : Bool) : Option Store := do
  let (.normal _,t) ← SmSuperOnce.body slot (flag v) cell h | none
  pure t

abbrev Assigned (h : Store) (v : Bool) := SmSuperOnce.Write slot (flag v) h cell

theorem assign_iff {h v t} : assign h v = some t ↔ Assigned h v t := by
  constructor
  · intro ok
    obtain ⟨_,made,done⟩ := unpack ok
    obtain ⟨_,write,rfl⟩ := SmSuperOnce.body_iff.mp made
    cases done
    exact write
  · intro ok
    exact repack (SmSuperOnce.body_iff.mpr ⟨_,ok,rfl⟩) rfl

def check (q : Trial) :=
  match q.layout.ctor with
  | some (.record none) => true
  | some (.record (some n)) => HarnessSelf.equal (q.argument.elim .undef num) (num n)
  | _ => false

def Checked (q : Trial) :=
  q.layout.ctor = some (.record none) ∨
  ∃ n, q.layout.ctor = some (.record (some n)) ∧ q.argument.elim Value.undef num = num n

theorem check_iff {q} : check q = true ↔ Checked q := by
  constructor
  · intro ok
    unfold check at ok
    split at ok
    · exact .inl ‹_›
    · exact .inr ⟨_,‹_›,(HarnessSelf.same_iff _ _).mp ok⟩
    · cases ok
  · rintro (a|⟨_,a,e⟩)
    · rw [check,a]
    · rw [check,a];exact (HarnessSelf.same_iff _ _).mpr e

def body (q : Trial) : FunctionNew.Base.Body Unit := fun _ h => do
  guard (check q)
  SmSuperOnce.body slot (flag true) cell h

theorem body_iff {q i h r} : body q i h = some r ↔
    Checked q ∧ ∃ t, Assigned h true t ∧ r = (.normal .undef,t) := by
  constructor
  · intro ok
    obtain ⟨_,test,action⟩ := unpack ok
    exact ⟨check_iff.mp (guarded test),SmSuperOnce.body_iff.mp action⟩
  · rintro ⟨checked,action⟩
    exact repack (held (check_iff.mpr checked)) (SmSuperOnce.body_iff.mpr action)

def Built (q : Trial) (h : Store) (c x : Nat) (t : Store) :=
  FunctionNew.Base.Constructed deny (body q) 0 c h.nodes.length h (.normal (.object x),t)

theorem Built.effects {q h c x t} (ok : Built q h c x t) :
    ∃ proto fresh,
      Get deny h c (key "prototype") (.object c) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (x,fresh) ∧
      h.node x = none ∧ fresh.node x = some (FunctionNew.Base.fresh 0 proto) ∧
      Checked q ∧ Assigned fresh true t := by
  have extract : ∀ r, FunctionNew.Base.Constructed deny (body q) 0 c h.nodes.length h r →
      r = (.normal (.object x),t) →
      ∃ proto fresh,
        Get deny h c (key "prototype") (.object c) h.nodes.length (.normal proto,h) ∧
        h.allocate (FunctionNew.Base.fresh 0 proto) = (x,fresh) ∧
        h.node x = none ∧ fresh.node x = some (FunctionNew.Base.fresh 0 proto) ∧
        Checked q ∧ Assigned fresh true t := by
    intro r made done
    cases made with
    | entered read alloc act =>
      obtain ⟨checked,_,effect,rfl⟩ := body_iff.mp act
      cases done
      cases SmSuperDispatch.unchanged read
      have fresh := FunctionNew.Base.entered_at alloc
      exact ⟨_,_,read,alloc,fresh.1,fresh.2.1,checked,effect⟩
    | _ => cases done
  exact extract _ ok rfl

end JsProof.Test262.SmClassConstruct
