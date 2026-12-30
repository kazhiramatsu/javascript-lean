import Test262SmStrictArrayPost
import Test262SmStrictArraySequence

/-!
Direct eval with a fresh function-local receiver and a same-realm caught TypeError. Throwing aborts construction of an optional surrounding result literal. Untaken packet elements cannot suppress the error. Normal method returns and unsupported routes both fail the asserted profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictArray
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Probe checkAll Verified TypeChecked)
open SmStrictSyntax (Store Ready next)
open EvalResult (Performs)

-- The projection separates the array invocation's local data from
-- the exception instances retained by the outer shell.
structure State where
  session : Option Memory
  errors : Store

def direct (e : Env) : EvalResult.Engine Invocation State where
  parse s := (decoded e s).map fun q => .body q.strict q
  eval isDirect strict q s := do
    guard (isDirect && strict == q.strict)
    let (.typeError,h) ← run q | none
    pure (.thrown (.object s.errors.nodes.length),⟨some h,next s.errors⟩)

def Passed (e : Env) (r : Request) (h : Memory) (errors : Store) :=
  Performs (direct e) true ⟨false,true⟩ (.primitive (.text r.code)) ⟨none,errors⟩
    (.thrown (.object errors.nodes.length)) ⟨some h,next errors⟩ ∧
    TypeChecked errors (next errors)

theorem transfer {e r q h}
    (read : SmStrictSyntax.Decoded (shape e) r.code q) (hit : Invoked q (.typeError,h))
    {s} (ok : Ready s) : Passed e r h s := by
  refine ⟨EvalResult.Performs.complete (directive:=q.strict) (body:=q)
    (c:=.thrown (.object s.nodes.length)) (text:=r.code) rfl rfl ?_ ?_,SmStrictBehavior.caught ok.caught⟩
  · change (decoded e r.code).map (fun v => EvalResult.Decoded.body v.strict v) = _
    rw [show decoded e r.code = some q from SmStrictSyntax.decoded_iff.mpr read];rfl
  · have call := invoke_iff.mpr hit
    refine repack (x:=()) ?_ (repack call ?_)
    · change guard (true && (q.strict == q.strict)) = some ()
      cases q.strict <;> rfl
    · rfl

def probe (e : Env) : Probe := fun r => do
  let .raises := r.goal | none
  let q ← decoded e r.code
  let (.typeError,h) ← run q | none
  pure (observed q h)

def Checked (e : Env) (r : Request) :=
  r.goal = .raises ∧ ∃ q h, SmStrictSyntax.Decoded (shape e) r.code q ∧
    Invoked q (.typeError,h) ∧ Captured q h ∧ ∀ s, Ready s → Passed e r h s

theorem correct (e : Env) (r : Request) : probe e r = some true ↔ Checked e r := by
  unfold probe Checked
  cases r.goal with
  | returns => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad.1)⟩
  | raises =>
    constructor
    · intro ok
      obtain ⟨q,read,ok⟩ := unpack ok
      obtain ⟨⟨out,h⟩,call,ok⟩ := unpack ok
      cases out with
      | typeError =>
        have shape := SmStrictSyntax.decoded_iff.mp read
        have hit := invoke_iff.mp call
        exact ⟨rfl,q,h,shape,hit,captured_iff.mp (Option.some.inj ok),fun _ => transfer shape hit⟩
      | _ => cases ok
    · rintro ⟨_,q,h,read,call,last,_⟩
      exact repack (SmStrictSyntax.decoded_iff.mpr read)
        (repack (invoke_iff.mpr call) (congrArg some (captured_iff.mpr last)))

def approved (p : Program) := checkAll (probe p.env) p.rows
def Runs (p : Program) := Verified (Checked p.env) p.rows

theorem approved_iff {p} : approved p = true ↔ Runs p :=
  SmStrictBehavior.verified_iff (correct p.env) p.rows

theorem effects {p r} (ok : Runs p) (seen : r ∈ p.rows) :
    Checked p.env r.tight ∧ Checked p.env r.loose := by
  obtain ⟨t,steps,_⟩ := ok.2
  exact steps.each seen

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictArray
