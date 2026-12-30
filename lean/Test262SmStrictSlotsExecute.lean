import Test262SmStrictSlotsStore
import ObjectOutcomeTrace

/-!
The length assignment reads back the descriptor on the normal path, while a bare indexed assignment returns the RHS. A deletion's false internal result becomes a strict TypeError through the ordinary Delete operator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSlots
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open SmStrictWrites (Store calls hooks props deletion pureExpr)

def assign (strict : Bool) (i : Nat) (x : V) (n : Nat) :=
  Assignment.Property.actions props strict (pureExpr (.object i)) (pureExpr x) (pureExpr (num n))

def remove (i : Nat) (x : V) : Deletion.Evaluation Unit Unit :=
  Deletion.computed (pureExpr (.object i)) (pureExpr x)

def deleted (strict : Bool) (h : Store) (i : Nat) (x : V) :=
  (Deletion.run deletion strict (remove i x) h).map (Outcome.map flag)

def Deleted (strict : Bool) (h : Store) (i : Nat) (x : V) (out : Outcome Unit V) :=
  ∃ r, Deletion.Deletes deletion strict (remove i x) h r ∧ Outcome.map flag r = out

theorem deleted_iff {strict h i x out} : deleted strict h i x = some out ↔ Deleted strict h i x out := by
  constructor
  · intro ok
    obtain ⟨r,hit,same⟩ := Assign.map_some ok
    exact ⟨r,Deletion.run_iff.mp hit,same⟩
  · rintro ⟨r,hit,rfl⟩
    rw [deleted,Deletion.run_iff.mpr hit];rfl

def action (strict : Bool) (i : Nat) (h : Store) : Action → Option (Outcome Unit V)
  | .length n => Outcome.after (Assignment.run (assign strict i (str "length") n) h)
      (fun _ t => get calls t i lengthKey (.object i) 1)
  | .prototype => deleted strict h i (str "prototype")
  | .update j n => Assignment.run (assign strict i (num j) n) h
  | .erase j => deleted strict h i (num j)

def Executes (strict : Bool) (i : Nat) (h : Store) (a : Action) (out : Outcome Unit V) :=
  match a with
  | .length n => Outcome.Follows (Assignment.Executes (assign strict i (str "length") n) h)
      (fun _ t => Get calls t i lengthKey (.object i) 1) out
  | .prototype => Deleted strict h i (str "prototype") out
  | .update j n => Assignment.Executes (assign strict i (num j) n) h out
  | .erase j => Deleted strict h i (num j) out

theorem action_iff {m i h a out} : action m i h a = some out ↔ Executes m i h a out := by
  cases a with
  | length => exact Outcome.after_iff (fun _ => Assignment.run_iff) (fun _ _ => get_iff.symm)
  | prototype | erase => exact deleted_iff
  | update => exact Assignment.run_iff

theorem updated {m i h j n v t} (ok : Executes m i h (.update j n) (.normal v,t)) : v = num n := by
  obtain ⟨_,_,_,_,rhs,_⟩ := Assignment.normal_iff.mp ok
  cases rhs
  rfl

theorem readSkipped {i h n t} (ok : Assignment.Executes (assign true i (str "length") n) h (.typeError,t)) :
    Executes true i h (.length n) (.typeError,t) := .typeError ok

def execute (q : Query) : Option (Outcome Unit V) := do
  let (i,h) ← create q.source
  action q.strict i h q.action

def model (f : Factory) : Model Query Unit :=
  ⟨SmStrictSyntax.analyze (shape f),Query.strict,execute⟩

def VerifiedRequest (f : Factory) (r : Request) :=
  ∃ q i h c t, SmStrictSyntax.Decoded (shape f) r.code q ∧ Created q.source i h ∧
     Executes q.strict i h q.action (c,t) ∧ r.goal.test c = true ∧
     ∀ s, SmStrictSyntax.Ready s → SmStrictBehavior.Delivered (model f) r c t s

theorem effects {f r} (ok : (model f).Checked r) : VerifiedRequest f r := by
  obtain ⟨q,c,t,read,hit,goal,seen⟩ := ok
  obtain ⟨⟨i,h⟩,init,run⟩ := unpack hit
  exact ⟨q,i,h,c,t,SmStrictSyntax.decoded_iff.mp read,created init,action_iff.mp run,goal,seen⟩

end JsProof.Test262.SmStrictSlots
