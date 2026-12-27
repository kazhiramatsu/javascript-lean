import Test262UpdateRun

/-!
Rules for nested updates. Capturing the result in an initializer is an
ordinary write after the update. Observing a value preserves the heap
produced by the expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)


inductive Evaluates (h : World) : Subject → V → World → Prop where
  | read : target h lhs = some ref → load h ref = some v → Evaluates h (.read lhs) v h
  | update : Objects.Update.Executes (actions lhs) op h (.normal v,t) →
      Evaluates h (.update op lhs) v t

def Viewed (h : World) (e : Expr) (v : V) (t : World) : Prop :=
  ∃ x, Evaluates h e.term x t ∧ view e.testNaN x = some v

inductive Initializer (h : World) : Init → V → World → Prop where
  | data : nest h value parts = some (v,t) → Initializer h (.data parts value) v t
  | empty : ObjectBox.literalObject h [] = (v,t) → Initializer h .empty v t
  | function : ObjectBox.generated h arg = (v,t) → Initializer h (.function arg) v t
  | wrapper : wrap h b arg = some (v,t) → Initializer h (.wrapper b arg) v t
  | evaluate : Viewed h e v t → Initializer h (.evaluate e) v t

inductive Step (h : World) : Command → World → Prop where
  | declare : Step h (.declare x) h
  | «initialize» : (ObjectBox.lookup h x).isSome = true → Initializer h arg v t →
      Step h (.initialize x arg) (ObjectBox.put t x v)
  | assign : target h lhs = some ref → save h ref value = some (.normal (),t) →
      Step h (.assign lhs value) t
  | run : Objects.Update.Executes (actions lhs) op h (.normal v,t) → Step h (.run op lhs) t
  | check {mode : Compound.Comparison} {expected : Expected} :
      Viewed h e v t → expected.result = some want → mode.test v want = true →
      Step h (.check mode e expected) t

variable {h t : World} {e : Expr} {c : Command} {v : V}

theorem evaluate_iff {s : Subject} : evaluate h s = some (v,t) ↔ Evaluates h s v t := by
  constructor
  · intro ok
    cases s with
    | read =>
      rw [evaluate] at ok
      obtain ⟨_,lhs,ok⟩ := unpack ok
      obtain ⟨_,read,done⟩ := unpack ok
      cases done
      exact .read lhs read
    | update =>
      rw [evaluate] at ok
      obtain ⟨⟨out,_⟩,hit,done⟩ := unpack ok
      cases out <;> cases done
      exact .update (Objects.Update.run_iff.mp hit)
  · intro proof
    cases proof with
    | read lhs get => rw [evaluate]; exact repack lhs (repack get rfl)
    | update run => rw [evaluate,Objects.Update.run_iff.mpr run]; rfl

theorem eval_iff : eval h e = some (v,t) ↔ Viewed h e v t := by
  unfold eval
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,expression,ok⟩ := unpack ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    exact ⟨_,evaluate_iff.mp expression,seen⟩
  · rintro ⟨_,expression,seen⟩
    exact repack (evaluate_iff.mpr expression) (repack seen rfl)

theorem init_iff {arg : Init} :
    initializeValue h arg = some (v,t) ↔ Initializer h arg v t := by
  constructor
  · intro ok
    cases arg with
    | data => exact .data ok
    | empty => exact .empty (Option.some.inj ok)
    | function => exact .function (Option.some.inj ok)
    | wrapper => exact .wrapper ok
    | evaluate => exact .evaluate (eval_iff.mp ok)
  · intro proof
    cases proof with
    | data ok | wrapper ok => exact ok
    | empty ok | function ok => exact congrArg some ok
    | evaluate ok => exact eval_iff.mpr ok

theorem step_iff : step h c = some t ↔ Step h c t := by
  constructor
  · intro ok
    cases c with
    | declare => cases ok; exact .declare
    | «initialize» =>
      rw [step] at ok
      obtain ⟨_,present,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,hit,done⟩ := unpack ok
      cases done
      exact .initialize (guarded present) (init_iff.mp hit)
    | assign =>
      rw [step] at ok
      obtain ⟨_,first,ok⟩ := unpack ok
      obtain ⟨⟨out,_⟩,hit,done⟩ := unpack ok
      cases out <;> cases done
      exact .assign first hit
    | run =>
      rw [step] at ok
      obtain ⟨⟨out,_⟩,hit,done⟩ := unpack ok
      cases out <;> cases done
      exact .run (Objects.Update.run_iff.mp hit)
    | check =>
      rw [step] at ok
      obtain ⟨⟨_,_⟩,hit,ok⟩ := unpack ok
      obtain ⟨_,value,ok⟩ := unpack ok
      obtain ⟨_,matchValue,done⟩ := unpack ok
      cases done
      exact .check (eval_iff.mp hit) value (guarded matchValue)
  · intro proof
    cases proof with
    | declare => rfl
    | «initialize» present hit => rw [step,present,init_iff.mpr hit]; rfl
    | assign lhs saved => rw [step]; exact repack lhs (repack saved rfl)
    | run hit => rw [step,Objects.Update.run_iff.mpr hit]; rfl
    | check hit value same =>
      rw [step]
      exact repack (eval_iff.mpr hit) (repack value (by rw [same]; rfl))
end JsProof.Test262.Update
