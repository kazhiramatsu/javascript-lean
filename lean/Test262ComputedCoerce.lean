import Test262ComputedCoerceParse
import Test262ComputedCoerceRun

/-!
Complete replay ties every conversion and every subsequent assertion to independently read syntax. The final count agrees exactly with the number of computed entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedCoerce
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Classes.WithComputed (Prim)
open ComputedOrder (Site Frame ValueDef Probe)
open ComputedAccess (fold Steps fold_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)

def logsMatch (expected : Option (Nat × Nat)) (s : State) : Prop :=
  match expected with
  | none => s.left = [] ∧ s.right = []
  | some (a,b) => s.left = [a] ∧ s.right = [b]

def checkLogs (expected : Option (Nat × Nat)) (s : State) : Bool :=
  match expected with
  | none => decide (s.left = [] ∧ s.right = [])
  | some (a,b) => decide (s.left = [a] ∧ s.right = [b])

theorem checkLogs_iff {expected s} : checkLogs expected s = true ↔ logsMatch expected s := by
  cases expected <;> simp only [checkLogs,logsMatch,decide_eq_true_eq]

def validate (p : Program) (f : Frame) (h : Classes.Store) : Bool :=
  let (keys,convert) := prepare p
  match fold (step keys f) ⟨convert,h⟩ p.entries with
  | none => false
  | some ready =>
    checkLogs p.logs ready.hooks.extra && decide (ready.hooks.extra.count = p.total) &&
      (ComputedOrder.validate ⟨false,false⟩ f ready.object p.observations).isSome

def check (p : Program) : Bool :=
  match ComputedOrder.begin p.site with
  | none => false
  | some (f,h) => validate p f h

def Effects (p : Program) :=
  ∃ f h ready final, ComputedOrder.begin p.site = some (f,h) ∧
    Steps (Step (prepare p).1 f) ⟨(prepare p).2,h⟩ p.entries ready ∧
    logsMatch p.logs ready.hooks.extra ∧ ready.hooks.extra.count = p.total ∧
    ComputedOrder.Observed ⟨false,false⟩ f ready.object p.observations final

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases init : ComputedOrder.begin p.site with
    | none => rw [check,init] at ok; cases ok
    | some pair =>
      obtain ⟨f,h⟩ := pair
      simp only [check,init,validate] at ok
      cases ran : fold (step (prepare p).1 f) ⟨(prepare p).2,h⟩ p.entries with
      | none => rw [ran] at ok; cases ok
      | some ready =>
        simp only [ran,Bool.and_eq_true,decide_eq_true_eq] at ok
        cases obs : ComputedOrder.validate ⟨false,false⟩ f ready.object p.observations with
        | none => rw [obs] at ok; cases ok.2
        | some final =>
          exact ⟨f,h,ready,final,init,(fold_iff step_iff).mp ran,checkLogs_iff.mp ok.1.1,
            ok.1.2,ComputedOrder.validate_all obs⟩
  · rintro ⟨f,h,ready,final,init,steps,logs,total,obs⟩
    have ran : fold (step (prepare p).1 f) ⟨(prepare p).2,h⟩ p.entries = some ready :=
      (fold_iff step_iff).mpr steps
    simp only [check,init,validate,ran,Bool.and_eq_true,decide_eq_true_eq,
      obs.replay,Option.isSome_some]
    exact ⟨⟨checkLogs_iff.mpr logs,total⟩,trivial⟩

theorem Effects.counter {p : Program} (ok : Effects p) : p.total = count p.entries := by
  obtain ⟨_,_,_,_,_,run,_,total,_⟩ := ok
  have n : 0 + count p.entries = count p.entries := Nat.zero_add _
  exact total.symm.trans ((exactly_once run).trans n)

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

end JsProof.Test262.ComputedCoerce
