import Test262EqualityHookStatements

/-!
Every command resumes on the previous post-state. The reader fixes the body and the reachable bindings in both Script modes. The last statement must assert successfully, so both Script completions are undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityHook
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Key)
open AnnexProperty (allowed permit)

inductive Command where
  | ret (r : Return)
  | query (q : Query) (expect : Expect)
  | examine (field : Check)
  deriving Lean.ToExpr

structure Program where
  body : Body
  commands : List Command
  deriving Lean.ToExpr

def step (body : Body) (h : World) : Command → Option World
  | .ret r => do
    let (v,t) ← rhs h r
    pure (assigned v t)
  | .query q e => do
    let out ← compare body h q
    guard (accepts e out)
    pure out.2
  | .examine field => verify h field

inductive Step (body : Body) (h : World) : Command → World → Prop where
  | ret : rhs h r = some (v,t) → Step body h (.ret r) (assigned v t)
  | query : Compared body h q out → accepts e out = true → Step body h (.query q e) out.2
  | examine : Verified h field t → Step body h (.examine field) t

theorem step_iff : step body h cmd = some t ↔ Step body h cmd t := by
  constructor
  · intro ok
    cases cmd with
    | ret =>
      obtain ⟨⟨_,_⟩,value,last⟩ := unpack ok
      cases last; exact .ret value
    | query =>
      obtain ⟨_,compared,rest⟩ := unpack ok
      obtain ⟨_,checked,last⟩ := unpack rest
      cases last; exact .query (compare_iff.mp compared) (allowed checked)
    | examine => exact .examine (verify_iff.mp ok)
  · intro steps
    cases steps with
    | ret value => exact repack value rfl
    | query compared checked =>
      exact repack (compare_iff.mpr compared) (repack (permit checked) rfl)
    | examine ok => exact verify_iff.mpr ok

def drive (body : Body) (h : World) : List Command → Option World
  | [] => some h
  | cmd::xs => do drive body (← step body h cmd) xs

inductive Steps (body : Body) : World → List Command → World → Prop where
  | nil : Steps body h [] h
  | cons : Step body h cmd t → Steps body t xs u → Steps body h (cmd::xs) u

theorem drive_iff : drive body h xs = some t ↔ Steps body h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok; exact .nil
    | cons cmd xs ih =>
      obtain ⟨_,first,tail⟩ := unpack ok
      exact .cons (step_iff.mp first) (ih tail)
  · intro hit
    induction hit with
    | nil => rfl
    | cons first _ ih => exact repack (step_iff.mpr first) ih

def endsWithAssertion : List Command → Bool
  | [] | [.ret _] | [.query _ .ignore] => false
  | [_] => true
  | _::xs => endsWithAssertion xs

def hasQuery : List Command → Bool
  | [] => false
  | .query .. :: _ => true
  | _::xs => hasQuery xs

def run (_strict : Bool) (p : Program) : Option World := do
  guard (endsWithAssertion p.commands && hasQuery p.commands)
  drive p.body (start p.body) p.commands

def Runs (_strict : Bool) (p : Program) (t : World) :=
  (endsWithAssertion p.commands && hasQuery p.commands) = true ∧ Steps p.body (start p.body) p.commands t

theorem run_iff : run mode p = some t ↔ Runs mode p t := by
  constructor
  · intro ok
    obtain ⟨_,endOk,steps⟩ := unpack ok
    exact ⟨allowed endOk,drive_iff.mp steps⟩
  · rintro ⟨endOk,steps⟩
    exact repack (permit endOk) (drive_iff.mpr steps)

theorem deterministic (left : Runs mode p t) (right : Runs mode' p u) : t = u :=
  Option.some.inj ((drive_iff.mpr left.2).symm.trans (drive_iff.mpr right.2))

theorem encounter (ok : Steps body h xs t) (found : hasQuery xs = true) :
    ∃ before q answer, Compared body before q answer := by
  induction ok with
  | nil => cases found
  | cons first _ ih =>
    cases first with
    | ret | examine => exact ih found
    | query compared _ => exact ⟨_,_,_,compared⟩

theorem Runs.conversion (ok : Runs mode p last) :
    ∃ before q answer, Compared p.body before q answer ∧
      Final q (observed p.body before) answer := by
  obtain ⟨h,q,a,hit⟩ := encounter ok.2 ((Bool.and_eq_true ..).mp ok.1).2
  exact ⟨h,q,a,hit,hit.after⟩

theorem capture_complete (step : Step .record h (.query q .ignore) t)
    (first : h.extra.count = 0) :
    Steps .record t [.examine (.count 1),.examine .receiver,.examine (.length 1),
      .examine (.first (ascii "default"))] t := by
  cases step with
  | @query _ _ answer ok _ =>
    obtain ⟨rig,_,_,conversion,done⟩ := ok
    obtain ⟨_,number,self,_,_,args,_,length,item⟩ := recorded conversion rig
    rw [first] at number
    cases done <;> exact .cons (.examine (.count number)) (.cons (.examine (.receiver self))
      (.cons (.examine (.length ⟨_,args,length⟩)) (.cons (.examine (.first ⟨_,args,item⟩)) .nil)))

theorem no_second_attempt (first : Step .relay h (.ret r) t)
    (object : ∀ a, r ≠ .literal a)
    (second : Step .relay t (.query q .typeError) u) :
    ∃ i o, h.node i = none ∧ t.node i = some o ∧ t.extra.ret = .object i ∧
      u = World.push t (.invoke target [defaultArg]) := by
  cases first with
  | ret made =>
    obtain ⟨i,o,_,fresh,hit,value⟩ := fresh_return made object
    cases second with
    | query compared _ =>
      exact ⟨i,o,fresh,hit,value,congrArg Prod.snd (no_fallback compared value)⟩

end JsProof.Test262.EqualityHook
