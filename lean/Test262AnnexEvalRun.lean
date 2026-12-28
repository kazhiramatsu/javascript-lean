import Test262AnnexEvalTrace

/-!
Script instantiation considers declarations on both sides of the call. Eval's fresh lexical environment has no conflicting binding here. Indirect and global direct calls share one projected global environment. The ordinary wrapper has no explicit return, drops its frame and preserves captured functions returned via global assignments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open GeneratorMeta (key unpack repack)
open LexicalDynamic (declare)

def setup : Option Slot → Option State
  | none => some {}
  | some name => do
    let g ← declare {} (key name.spelling) false
    pure {globals := g}

theorem setup_count {slot s} (ok : setup slot = some s) : s.checked = 0 := by
  cases slot with
  | none => cases ok; rfl
  | some x =>
    rw [setup] at ok
    obtain ⟨_,_,eq⟩ := unpack ok
    cases eq
    rfl

def returned (route : Route) (out : Outcome) : V × State :=
  match route with
  | .procedure => (.undef,{out.2 with locals := {}})
  | .direct | .indirect => (out.1.getD .undef,out.2)

theorem release (v t) :
    (returned .procedure (v,t)).1 = .undef ∧
    (returned .procedure (v,t)).2.locals = {} ∧
    (returned .procedure (v,t)).2.globals = t.globals := ⟨rfl,rfl,rfl⟩

theorem global_calls (o : Outcome) : returned .direct o = returned .indirect o := rfl

def callEval (route : Route) (cs : Code) (s : State) : Option (V × State) := do
  let u ← instantiate route.home true cs s
  let out ← run route.home cs none u
  pure (returned route out)

def Evaluated (route : Route) (cs : Code) (s : State) (output : V × State) :=
  ∃ u v, Instantiated route.home true cs s u ∧
    Trace route.home cs none u v ∧ returned route v = output

theorem eval_iff {route cs s out} :
    callEval route cs s = some out ↔ Evaluated route cs s out := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,rest,eq⟩ := unpack ok
    exact ⟨_,_,instantiate_iff.mp first,run_iff.mp rest,Option.some.inj eq⟩
  · rintro ⟨_,_,first,rest,rfl⟩
    exact repack (instantiate_iff.mpr first) (repack (run_iff.mpr rest) rfl)

theorem Evaluated.count {route cs s out} (ok : Evaluated route cs s out) :
    out.2.checked = s.checked + claims cs := by
  obtain ⟨u,v,made,trace,rfl⟩ := ok
  have n := trace.count
  rw [made.count] at n
  cases route <;> exact n

def execute (p : Program) : Option Outcome := do
  let s ← setup p.script.snapshot
  let u ← instantiate .global false (p.script.prior ++ p.script.following) s
  let start ← run .global p.script.prior none u
  let out ← callEval p.script.route p.body start.2
  run .global p.script.following (some out.1) out.2

def Execution (p : Program) (z : Outcome) :=
  ∃ s u a b, setup p.script.snapshot = some s ∧
    Instantiated .global false (p.script.prior ++ p.script.following) s u ∧
    Trace .global p.script.prior none u a ∧
    Evaluated p.script.route p.body a.2 b ∧
    Trace .global p.script.following (some b.1) b.2 z

theorem execute_iff {p z} : execute p = some z ↔ Execution p z := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    obtain ⟨_,d,e⟩ := unpack ok
    exact ⟨_,_,_,_,a,instantiate_iff.mp b,run_iff.mp c,eval_iff.mp d,run_iff.mp e⟩
  · rintro ⟨_,_,_,_,a,b,c,d,e⟩
    exact repack a (repack (instantiate_iff.mpr b) (repack (run_iff.mpr c)
      (repack (eval_iff.mpr d) (run_iff.mpr e))))

def total (p : Program) :=
  claims p.script.prior + claims p.body + claims p.script.following

theorem Execution.count {p z} (ok : Execution p z) : z.2.checked = total p := by
  obtain ⟨_,_,_,_,a,b,c,d,e⟩ := ok
  rw [e.count,d.count,c.count,b.count,setup_count a,Nat.zero_add,total]

theorem Execution.unique {p z w} (first : Execution p z) (second : Execution p w) :
    z = w :=
  Option.some.inj ((execute_iff.mpr first).symm.trans (execute_iff.mpr second))

def check (p : Program) : Bool :=
  match execute p with
  | some (v,s) => decide (v.getD .undef = .undef) && decide (0 < s.checked)
  | none => false

def Observed (p : Program) :=
  ∃ z, Execution p z ∧ z.1.getD .undef = .undef ∧ z.2.checked = total p ∧
    0 < z.2.checked

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    rw [check] at ok
    split at ok
    · rename_i v s hit
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
      have runs := execute_iff.mp hit
      exact ⟨_,runs,ok.1,runs.count,ok.2⟩
    · cases ok
  · rintro ⟨⟨v,s⟩,runs,final,_,n⟩
    rw [check,execute_iff.mpr runs]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true final,decide_eq_true n⟩

end JsProof.Test262.AnnexEval
