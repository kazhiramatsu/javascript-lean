import Test262DynamicReuseRead
import Test262DynamicNativePromise

/-!
A direct call of the realm's unmodified eval with a String. Read all the decoded units as a single import expression statement. Preserve the current Script as the active referrer while pushing a lexical environment, and restore the outer context with the evaluated promise. Host compilation of this string is an explicit prerequisite.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicEval
open Values
open DynamicActive (Batch)
open Objects.Assign (bind_some_iff)
open ModuleAsync.Read (take)
open DynamicReuse.Read (literal)

-- Decode the String value in Lean and check that its byte projection
-- reconstructs every UTF-16 unit before applying the Script lexer.
def decode (units : Text) : Option String := do
  let raw ← Modules.Parse.ascii units
  guard (decide ((bytes raw).map Char.toNat = units))
  return raw

def scan (raw : String) := Runtime.Lex.scan true ((bytes raw).length+1) true (bytes raw)

def body (units : Text) : Option Text := do
  let raw ← decode units
  let ts ← scan raw
  let (path,rest) ← literal ts
  let [] ← take [.semi] rest | none
  return path

structure Code (units path : Text) : Prop where
  parsed : body units = some path
  expression : ∃ raw ts t, Modules.Parse.ascii units = some raw ∧
    (bytes raw).map Char.toNat = units ∧
    Runtime.Lex.Scanned true true (bytes raw) ts ∧ literal ts = some (path,t) ∧
    take [.semi] t = some []

theorem read {units path} (ok : body units = some path) : Code units path := by
  refine ⟨ok,?_⟩
  unfold body at ok
  obtain ⟨raw,decoded,ok⟩ := bind_some_iff.mp ok
  unfold decode at decoded
  obtain ⟨_,text,decoded⟩ := bind_some_iff.mp decoded
  obtain ⟨_,all,decoded⟩ := bind_some_iff.mp decoded
  cases decoded
  obtain ⟨ts,scanned,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨p,t⟩,request,ok⟩ := bind_some_iff.mp ok
  obtain ⟨tail,ending,ok⟩ := bind_some_iff.mp ok
  cases tail with
  | cons => cases ok
  | nil =>
    cases ok
    exact ⟨_,ts,t,text,of_decide_eq_true (DynamicArgument.guard_ok all),
      Runtime.Lex.scan_sound scanned,request,ending⟩

-- Both lexical and variable environment depths are relative to the
-- outer Script. The inner program has no declarations or free names.
structure Context where
  script : String
  strict : Bool
  lexical : Nat := 0
  variables : Nat := 0
  deriving Repr

def push (c : Context) : Context :=
  {c with lexical := c.lexical+1,variables := if c.strict then c.lexical+1 else c.variables}

theorem inherited (c : Context) :
    (push c).script = c.script ∧ (push c).strict = c.strict ∧
    (push c).lexical = c.lexical+1 ∧
      (push c).variables = (if c.strict then c.lexical+1 else c.variables) :=
  ⟨rfl,rfl,rfl,rfl⟩

structure Returned where
  context : Context
  referrer : String
  value : Async.Value
  calls : Batch
  deriving Repr

def execute (frames : List Context) (s : Batch) (path : Text) : Option Returned := do
  let active :: caller :: _ := frames | none
  let (id,t) ← DynamicActive.capability (.literal path) DynamicReuse.ordinary s
  return ⟨caller,active.script,.promise id,t⟩

def perform (c : Context) (s : Batch) (units : Text) : Option Returned := do
  let path ← body units
  execute [push c,c] s path

structure Evaluated (c : Context) (s : Batch) (units path : Text) (r : Returned) : Prop where
  source : Code units path
  steps : perform c s units = some r
  active : execute [push c,c] s path = some r
  outer : r.context = c
  owner : r.referrer = c.script
  reference : r.value = .promise s.tasks.fresh
  fresh : r.calls.tasks.fresh = s.tasks.fresh+1
  pending : r.calls.tasks.lookup s.tasks.fresh = some (.pending [])
  previous : ∀ i, i < s.tasks.fresh → r.calls.tasks.lookup i = s.tasks.lookup i
  requests : r.calls.requests = s.requests ++ [⟨s.tasks.fresh,.literal path,path,[]⟩]

def response (c : Context) (s : Batch) (path : Text) : Returned :=
  ⟨c,c.script,.promise s.tasks.fresh,(DynamicActive.submit (.literal path) s).2⟩

theorem resumed {units path} (h : Code units path) (c : Context) (s : Batch) :
    Evaluated c s units path (response c s path) := by
  have step : execute [push c,c] s path = some (response c s path) := by
    unfold execute
    exact bind_some_iff.mpr ⟨_,DynamicActive.dispatched _ _ _,rfl⟩
  exact ⟨h,bind_some_iff.mpr ⟨_,h.parsed,step⟩,step,rfl,rfl,rfl,rfl,s.tasks.allocated,
    fun i lt => s.tasks.alloc_preserves i lt,rfl⟩

theorem iff_result {c s units r} : perform c s units = some r ↔
    ∃ path, Evaluated c s units path r := by
  constructor
  · intro h
    obtain ⟨path,parsed,step⟩ := bind_some_iff.mp h
    have run := resumed (read parsed) c s
    cases Option.some.inj (step.symm.trans run.active)
    exact ⟨_,run⟩
  · rintro ⟨_,h⟩; exact h.steps

end JsProof.Test262.DynamicEval
