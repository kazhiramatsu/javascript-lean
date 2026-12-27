import Test262ClassSuperBody

/-!
Connect ordinary descriptor dispatch to the two super references.
A successful setter returns undefined but the complete expression
evaluates to the original right-hand side in either script mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSuper
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Scope Name)
open JsProof.Test262.Runtime (Lexeme)

def Member.args : Member → List V
  | .setter n .. => [num n]
  | _ => []

def Member.result (v : V) : Member → V
  | .setter .. => .undef
  | _ => v

def Member.value (v : V) : Member → V
  | .setter n .. => num n
  | _ => v

def callback (s : Site) (p : Trial) : Objects.Calls State := fun fn self args h =>
  if fn = s.child ∧ self = .object s.scope.self ∧ args = p.child.args then
    match s.body p h with
    | some (v,t) => (.normal (p.child.result v),t)
    | none => (.throwValue .undef,h)
  else (.throwValue .undef,h)

def externalHooks (s : Site) (p : Trial) : Hooks State :=
  {plain with calls := callback s p}

def assignment (s : Site) (p : Trial) (strict : Bool) (n : Nat) :=
  Objects.Assignment.Property.actions (externalHooks s p) strict s.scope.receiver
    (constant (str p.name)) (constant (num n))

variable {s : Site} {p : Trial} {h t : World} {v : V}

theorem call_child (body : Body s p h v t) :
    callback s p s.child (.object s.scope.self) p.child.args h =
      (.normal (p.child.result v),t) := by
  rw [callback,ite_eq_left (And.intro rfl (And.intro rfl rfl)),body_iff.mpr body]

theorem method_call (k : p.child = .method) (found : Entered s p) (ran : Body s p s.heap v t) :
    Get (callback s p) s.heap s.scope.self p.memberKey (.object s.scope.self) s.heap.nodes.length
      (.normal (.object s.child),s.heap) ∧
    callback s p s.child (.object s.scope.self) [] s.heap = (.normal v,t) := by
  have called := call_child ran
  rw [k] at called
  refine ⟨⟨_,found,?_⟩,called⟩
  unfold Site.hit
  rw [k]
  exact .data

theorem accessor_get (k : p.child = .getter) (found : Entered s p) (ran : Body s p s.heap v t) :
    Get (callback s p) s.heap s.scope.self p.memberKey (.object s.scope.self) s.heap.nodes.length
      (.normal v,t) := by
  have called := call_child ran
  rw [k] at called
  refine ⟨_,found,?_⟩
  unfold Site.hit
  change callback s p s.child (.object s.scope.self) [] s.heap = (.normal v,t) at called
  rw [k,← called]
  exact .getter

theorem accessor_set {n arg want : Nat} (k : p.child = .setter n arg want)
    (found : Entered s p) (ran : Body s p s.heap v t) :
    Objects.Set (callback s p) s.heap s.scope.self p.memberKey (num n) (.object s.scope.self)
      s.heap.nodes.length (.normal true,t) := by
  have called := call_child ran
  rw [k] at called
  refine ⟨_,found,?_⟩
  unfold Site.hit
  rw [k]
  have wrote := Objects.Write.setter (call := callback s p) (h := s.heap)
    (k := p.memberKey) (v := num n) (this := .object s.scope.self) (g := none)
    (s := s.child) (e := false) (c := true)
  change callback s p s.child (.object s.scope.self) [num n] s.heap = (.normal .undef,t) at called
  rw [called] at wrote
  exact wrote

theorem setter_expression {n arg want : Nat} (k : p.child = .setter n arg want)
    (found : Entered s p) (ran : Body s p s.heap v t) (strict : Bool) :
    Objects.Assignment.Executes (assignment s p strict n) s.heap (.normal (num n),t) ∧
    num n = num arg ∧ v = num want := by
  have written := accessor_set k found ran
  obtain ⟨pre,_,_,_,post⟩ := ran
  rw [k] at pre post
  refine ⟨?_,of_decide_eq_true pre,of_decide_eq_true post⟩
  apply Objects.Assignment.Property.success.mpr
  exact ⟨.object s.scope.self,s.heap,str p.name,s.heap,s.heap,rfl,rfl,rfl,
    .normal rfl (.normal rfl ⟨_,written,by cases strict <;> rfl⟩)⟩
end JsProof.Test262.ClassSuper
