import Test262ReferenceUpdateRead

/-!
The certificate computes the expected list once from the parsed subject. Its equivalence to actual executions in both strictness modes includes the final descriptors, getter receiver, increment, and source-level assertion values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceUpdate
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open Objects.Update (Position Operation)
open Compound.ArithmeticNumber (sum)

def check (p : Program) := decide (p.expects = expected p.kind)

def Passed (strict : Bool) (p : Program) :=
  run strict p.kind = some ⟨final p.kind,p.expects⟩

theorem check_iff (strict : Bool) : check p = true ↔ Passed strict p := by
  unfold check Passed
  rw [evaluated]
  constructor
  · intro ok
    rw [of_decide_eq_true ok]
  · intro eq
    exact decide_eq_true (congrArg Trace.checks (Option.some.inj eq)).symm

theorem map_target (ok : Passed strict ⟨.map present pos,xs⟩) :
    xs = [nan] ∧
    Objects.Update.Executes (member strict false) (op pos) (initialized present)
      (.normal nan,afterMap) ∧
    (afterMap.node 4).bind (fun o => o.own (key "foo")) = some (.fresh nan) :=
  ⟨of_decide_eq_true ((check_iff strict).mpr ok),(lookup strict present pos).2.1,rfl⟩

theorem getter_target (ok : Passed strict ⟨.getter,xs⟩) :
    xs = [str "number",str "number",num 1] ∧
    Getter.valueOf strict "x" (Getter.stored 0) = some (num 1,Getter.stored 0) ∧
    Getter.valueOf strict "y" (Getter.stored 0) = some (num 1,Getter.stored 1) ∧
    Objects.Update.Executes (lexical strict "count") (op .after)
      (Getter.stored 0) (.normal (num 0),Getter.stored 1) := by
  obtain ⟨x,_,y,_⟩ := Getter.once strict
  refine ⟨of_decide_eq_true ((check_iff strict).mpr ok),x,y,Getter.exact_counter ?_⟩
  cases strict <;> rfl

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧ Passed strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : check p = true) (strict) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,(check_iff strict).mp ran⟩

theorem replay (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,seen,read,ok⟩ := ok
  exact ⟨ts,p,seen,parse_iff.mpr read,(check_iff strict).mpr ok⟩

end JsProof.Test262.ReferenceUpdate
