import Test262ThisDynamicFrames

/-!
The success relation recovers every literal and the entire inner program. An event retains the outer frame, the dynamically entered frame and the compared value. The registered grammar has at most two operations, with no intervening mutation. The second operation is performed only after a successful first check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisDynamic
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame Site Reader)
open ThisNest (bare classified)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)

inductive Goal where
  | tag (different : Bool)
  | alias (different : Bool)
  | caller
  | truth
  deriving Lean.ToExpr

def testValue (guarded different : Bool) (x y : V) :=
  let same := if guarded then GeneratorMeta.strict x y else Properties.same x y
  if different then !same else same

def passes (guarded : Bool) (outer : Context) (v : V) : Goal → Bool
  | .tag neg => testValue guarded neg v (str "undefined")
  | .alias neg => testValue guarded neg v root
  | .caller => testValue guarded false v outer.receiver
  | .truth => if guarded then GeneratorMeta.truth v else Properties.same v (flag true)

structure Task where
  src : Source
  goal : Goal
  deriving Lean.ToExpr

structure Event where
  code : Code
  caller : Context
  active : Context
  result : V

def execute (strict : Bool) (site : Site) (target : Option Target) (guarded : Bool)
    (test : Task) : Option Event := do
  let code ← compile test.src
  let caller := enter strict site
  let active := context caller code.force test.src.origin
  let result ← evaluate strict target active code.query
  if passes guarded caller result test.goal then some ⟨code,caller,active,result⟩
  else none

structure Observed (strict : Bool) (site : Site) (target : Option Target) (guarded : Bool)
    (test : Task) (ev : Event) : Prop where
  parsed : Compiled test.src ev.code
  caller : enter strict site = ev.caller
  active : context ev.caller ev.code.force test.src.origin = ev.active
  result : evaluate strict target ev.active ev.code.query = some ev.result
  compared : passes guarded ev.caller ev.result test.goal = true

theorem execute_iff :
    execute strict site target guarded test = some ev ↔
    Observed strict site target guarded test ev := by
  constructor
  · intro ok
    obtain ⟨code,read,ok⟩ := unpack ok
    obtain ⟨result,returned,ok⟩ := unpack ok
    split at ok
    next cmp => cases ok; exact ⟨compiled_iff.mp read,rfl,rfl,returned,cmp⟩
    next => cases ok
  · intro ok
    obtain ⟨code,caller,active,result⟩ := ev
    obtain ⟨read,hc,ha,returned,cmp⟩ := ok
    dsimp only at read hc ha returned cmp
    subst caller active
    exact repack (compiled_iff.mpr read) (repack returned (ite_eq_left cmp))

theorem Observed.exact_source (ok : Observed strict site target guarded test ev) :
    AnnexConflict.Decoded (body test.src.origin) [test.src.text] ev.code ∧
    ThisForward.origin strict site initial = some (ev.caller.receiver,initial) ∧
    ev.active.receiver = (context ev.caller ev.code.force test.src.origin).receiver :=
  ⟨ok.parsed.recovered,by rw [← ok.caller];exact entered ..,congrArg Context.receiver ok.active.symm⟩


theorem Observed.direct_frame (ok : Observed strict site target guarded test ev)
    (origin : test.src.origin = .direct) :
    ev.active.receiver = ev.caller.receiver ∧
    (ev.active.strict = true ↔ ev.caller.strict = true ∨ ev.code.force = true) := by
  rw [← ok.active,origin]
  exact direct ..

theorem Observed.indirect_frame (ok : Observed strict site target guarded test ev)
    (origin : test.src.origin = .alias) :
    ev.active.receiver = root ∧ ev.active.strict = ev.code.force := by
  rw [← ok.active,origin]
  exact indirect ..

theorem Observed.constructor (ok : Observed strict site target guarded test ev)
    (origin : test.src.origin = .maker construct) (s : DynamicFunction.Trace) :
    Objects.DynamicFunction.Prepared DynamicFunction.argument DynamicFunction.toText s
      [argument test.src.text] (.ok ⟨[],test.src.text⟩,s) ∧
    FunctionInstance.resolves DynamicFunction.base (DynamicFunction.target (form construct))
      DescriptorScripts.prototypeKey FunctionGate.proto = some DynamicFunction.base ∧
    ev.active.strict = ev.code.force ∧
    Frame ev.active.strict initial .undef ev.active.receiver initial ∧
    (classified ev.active.receiver = str "undefined" ↔ ev.code.force = true) := by
  rw [← ok.active,origin]
  exact ⟨prepared ..,intrinsic _,made ..⟩

theorem Observed.callee (ok : Observed strict site (some f) guarded test ev)
    (op : ev.code.query = .invoke) :
    Frame (f.mode strict) initial .undef (f.receiver strict) initial ∧
    ev.result = f.answer strict ∧
    (ev.result = flag true ↔ f.mode strict ≠ f.different) := by
  have read := ok.result
  rw [op] at read
  have eq : f.answer strict = ev.result := Option.some.inj read
  rw [← eq]
  exact ⟨(f.correct strict initial).1,rfl,(f.correct strict initial).2.2⟩

structure Program where
  site : Site
  target : Option Target
  guarded : Bool
  first : Task
  last : Option Task
  deriving Lean.ToExpr

def Program.count (p : Program) :=
  if p.guarded then 0 else if p.last.isSome then 2 else 1

def run (strict : Bool) (p : Program) : Option (List Event) := do
  let first ← execute strict p.site p.target p.guarded p.first
  match p.last with
  | none => some [first]
  | some last => do
    let second ← execute strict p.site p.target p.guarded last
    some [first,second]

inductive Runs (strict : Bool) (p : Program) : List Event → Prop
  | one : Observed strict p.site p.target p.guarded p.first a →
      p.last = none → Runs strict p [a]
  | two : Observed strict p.site p.target p.guarded p.first a →
      p.last = some task → Observed strict p.site p.target p.guarded task b → Runs strict p [a,b]

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    obtain ⟨x,first,ok⟩ := unpack ok
    cases next : p.last with
    | none => rw [next] at ok; cases ok; exact .one (execute_iff.mp first) next
    | some task =>
      rw [next] at ok
      obtain ⟨_,second,done⟩ := unpack ok
      cases done
      exact .two (execute_iff.mp first) next (execute_iff.mp second)
  · intro ok
    cases ok with
    | one first end_ => exact repack (execute_iff.mpr first) (by rw [end_])
    | two first next second =>
      refine repack (execute_iff.mpr first) ?_
      rw [next]
      exact repack (execute_iff.mpr second) rfl

theorem Runs.unique (a : Runs strict p left) (b : Runs strict p right) : left = right :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Runs.count (ok : Runs strict p out) :
    p.count = if p.guarded then 0 else out.length := by
  cases ok with
  | one _ last | two _ last _ =>
    rw [Program.count,last]
    cases p.guarded <;> rfl

end JsProof.Test262.ThisDynamic
