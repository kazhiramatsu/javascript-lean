import Test262BufferBrandRead

/-!
CompareArray is required for the two methods and absent from the getter cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBrand
open JsProof.Values JsProof.Objects

def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def approved (helper : Bool) (p : Program) := check p && (p.helper == helper)

def Verified (helper strict : Bool) (src : String) :=
  ∃ ts p r, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p r ∧
    p.helper = helper

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Verified helper strict (script strict raw) := by
  obtain ⟨both,enabled⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨last,steps⟩ := (check_iff p).mp both strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,steps,
    beq_iff_eq.mp enabled⟩

theorem Verified.replay {helper strict src}
    (ok : Verified helper strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,r,lexed,parsed,steps,helper⟩ := ok
  refine ⟨ts,p,lexed,parsed,?_⟩
  rw [approved,Bool.and_eq_true,check_iff,beq_iff_eq]
  refine ⟨fun mode => ⟨r,steps.uniform mode⟩,helper⟩


theorem Verified.complete {helper strict src} (ok : Verified helper strict src)
    (callbacks : JsProof.Objects.Buffers.Lock.Coercions S) (s : S) :
    ∃ ts p os, LexedWith lex strict src ts ∧ parse ts = some p ∧
      ts.map Runtime.Token.lexeme = Read.terms p ∧ p.helper = helper ∧
      run strict p = some os ∧ os.map Observation.origin = p.group.attempts ∧
      p.count = 1 + os.length * (if helper then 2 else 1) ∧
      ∀ o ∈ os, o.args = arguments p.method ∧ Reference p.method o.origin ∧
        JsProof.Objects.Buffers.Lock.invoke callbacks p.method (lookup o.receiver) s = (.typeError,s) := by
  obtain ⟨ts,p,os,tokens,consumed,done,routed⟩ := ok
  refine ⟨ts,p,os,tokens,consumed,parsed consumed,routed,run_iff.mpr done,
    done.steps.order.1,?_,done.steps.each callbacks s⟩
  rw [Program.count,done.steps.order.2,routed]

end JsProof.Test262.BufferBrand
