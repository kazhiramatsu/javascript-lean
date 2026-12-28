import Test262BlockBindingsRun

/-!
Every successful statement execution restores the incoming active chain even across abrupt control. Lifetime and retained addresses are separated. A returned, caught or thrown inner block cannot recycle the addresses used to capture a lexical binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

structure Stable (s t : State) : Prop where
  scope : t.env.active = s.env.active
  mode : t.strict = s.strict
  supply : s.env.next ≤ t.env.next

theorem Stable.refl (s : State) : Stable s s := ⟨rfl,rfl,Nat.le_refl _⟩

theorem Stable.trans {s t u} (h : Stable s t) (k : Stable t u) : Stable s u :=
  ⟨k.scope.trans h.scope,k.mode.trans h.mode,Nat.le_trans h.supply k.supply⟩

theorem init_frame {s x v t} (h : State.init s x v = some t) : Stable s t := by
  obtain ⟨_,_,h⟩ := unpack h
  obtain ⟨_,_,h⟩ := unpack h
  cases h
  exact ⟨rfl,rfl,Nat.le_refl _⟩

theorem write_frame {s x v t} (h : State.store s x v = some t) : Stable s t := by
  obtain ⟨_,_,h⟩ := unpack h
  obtain ⟨⟨c,_⟩,_,h⟩ := unpack h
  cases c <;> cases h
  exact ⟨rfl,rfl,Nat.le_refl _⟩

theorem copied_frame {s t} (h : State.copy s = some t) : Stable s t := by
  cases b : s.strict with
  | true => rw [strict_copy h b]; exact .refl _
  | false =>
    obtain ⟨_,_,_,_,_,w,rfl⟩ := sloppy_copy h b
    exact ⟨rfl,(write_frame w).mode,(write_frame w).supply⟩

theorem primitive_frame {s op c t} (h : primitive s op = some (c,t)) : Stable s t := by
  cases op with
  | skip | raise | jump => cases h; exact .refl _
  | fail => cases h
  | ret =>
    obtain ⟨_,_,h⟩ := unpack h
    cases h
    exact ⟨rfl,rfl,Nat.le_refl _⟩
  | init =>
    obtain ⟨_,_,h⟩ := unpack h
    obtain ⟨_,init,h⟩ := unpack h
    cases h
    exact init_frame init
  | write =>
    obtain ⟨_,_,h⟩ := unpack h
    obtain ⟨_,assigned,h⟩ := unpack h
    cases h
    exact write_frame assigned
  | check =>
    obtain ⟨_,test,h⟩ := unpack h
    cases h
    obtain ⟨_,_,test⟩ := unpack test
    obtain ⟨_,_,test⟩ := unpack test
    obtain ⟨_,_,test⟩ := unpack test
    cases test
    exact ⟨rfl,rfl,Nat.le_refl _⟩
  | allocate =>
    obtain ⟨_,saved,h⟩ := unpack h
    cases h
    obtain ⟨_,init,saved⟩ := unpack saved
    cases saved
    exact ⟨(init_frame init).scope,(init_frame init).mode,(init_frame init).supply⟩
  | publish =>
    obtain ⟨_,copied,h⟩ := unpack h
    cases h
    exact copied_frame copied

theorem open_mode (s : State) (ds : List Binder) : (s.openBlock ds).strict = s.strict := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (s.push d)

theorem Exec.frame {cmd s c t} (ok : Exec cmd s c t) : Stable s t := by
  induction ok with
  | step h => exact primitive_frame h
  | next _ _ _ a b | cleanup _ _ a b => exact a.trans b
  | stop _ _ h | noCatch _ _ h => exact h
  | scope _ inside =>
    refine ⟨rfl,inside.mode.trans (open_mode ..),Nat.le_trans ?_ inside.supply⟩
    rw [next_block]
    exact Nat.le_add_right ..
  | caught _ _ _ before after =>
    exact before.trans ⟨rfl,after.mode,Nat.le_trans (Nat.le_succ _) after.supply⟩
  | call load _ inner =>
    obtain ⟨_,_,load⟩ := unpack load
    obtain ⟨_,_,load⟩ := unpack load
    obtain ⟨_,_,load⟩ := unpack load
    cases load
    exact ⟨rfl,inner.mode,inner.supply⟩

theorem Exec.scope_supply {ds body s c t} (ok : Exec (.scope ds body) s c t) :
    s.env.next + ds.length ≤ t.env.next := by
  cases ok with
  | scope h => rw [← next_block]; exact h.frame.supply

theorem thrown_restored {ds body s v t} (ok : Exec (.scope ds body) s (.thrown v) t) :
    t.env.active = s.env.active ∧ s.env.next + ds.length ≤ t.env.next :=
  ⟨ok.frame.scope,ok.scope_supply⟩

theorem handler_entry (s : State) (x : String) (v : V) :
    (catcher s x v).load x = some v ∧
    (catcher s x v).site x = some s.env.next :=
  ⟨visible s ⟨x,false⟩ v,(newly_bound s ⟨x,false⟩).1⟩

end JsProof.Test262.BlockBindings
