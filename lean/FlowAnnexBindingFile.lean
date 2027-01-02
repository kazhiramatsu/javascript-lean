import FlowAnnexBindingCatch
import FlowAnnexBindingLexical
import Test262AnnexBinding

/-!
Run all four eval experiments from the empty State. The machine
determines the complete Output, including the mutable snapshot object.
A separate sequence checks every expected literal and rejects excess
values. Fresh-local nonleakage follows from execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBindingComposition
open Objects Flow.Linear AnnexBinding
open AnnexEval (State Home V Form Block Literal)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {form : Form} {s t : State} {x y : V} {strict : Bool} {n : Nat}


variable {p : AnnexBinding.Program} {out : Output}

def execute (p : AnnexBinding.Program) : Code State Seen :=
  match p.site with
  | .lexicalScope home => withLet home p.n p.form
  | .catchScope home => withCatch home p.n p.form
  | .existingParameter => existing p.n p.form
  | .freshLocal => fresh p.n p.form

theorem canonical (p : AnnexBinding.Program) : Produces (execute p) {} (result p) := by
  unfold execute result
  cases p.site with
  | lexicalScope => exact lexical_runs ..
  | catchScope => exact catch_runs ..
  | existingParameter => exact existing_runs ..
  | freshLocal => exact fresh_runs ..

theorem execute_iff : Produces (execute p) {} out ↔ run p = some out := by
  rw [result_eq,Option.some.injEq]
  exact ⟨fun done => unique (canonical p) done,fun eq => eq ▸ canonical p⟩

theorem disjoint (ran : Produces (execute p) {} out) (fresh : p.site = .freshLocal) :
    AnnexConflict.Missing out.scope ∧ out.captured.own (key "f") = none := by
  rw [unique ran (canonical p),result,fresh]
  exact ⟨no_leak ..,(snapshots_disjoint ..).1⟩

def expect : List V → List Literal → Code State Unit
  | [],[] => .done ()
  | v::vs,l::ls => insist (decide (v = l.value)) (expect vs ls)
  | _,_ => .blocked "wrong number of observations"

theorem expect_iff {vs : List V} {ls : List Literal} :
    Trace (expect vs ls) s () t ↔ vs = ls.map Literal.value ∧ s = t := by
  induction vs generalizing ls with
  | nil =>
    cases ls with
    | nil => exact ⟨fun h => ⟨rfl,(done_iff.mp h).2⟩,fun h => done_iff.mpr ⟨rfl,h.2⟩⟩
    | cons => rw [Trace,trace_iff];exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | cons v vs ih =>
    cases ls with
    | nil => rw [Trace,trace_iff];exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
    | cons l ls =>
      rw [expect,List.map_cons,List.cons.injEq,and_assoc]
      by_cases eq : v = l.value
      · rw [decide_eq_true eq,← ih]
        exact ⟨fun h => ⟨eq,h⟩,fun h => h.2⟩
      · rw [decide_eq_false eq,Trace,trace_iff]
        exact ⟨(fun h => nomatch h),fun h => False.elim (eq h.1)⟩

def verify (p : AnnexBinding.Program) :=
  (execute p).bind fun seen => expect seen.2 p.expected

def Observed (p : AnnexBinding.Program) := ∃ t, Trace (verify p) {} () t

theorem observed_iff : Observed p ↔ AnnexBinding.Observed p := by
  constructor
  · rintro ⟨_,done⟩
    obtain ⟨⟨g,vs⟩,u,ran,validated⟩ := bind_iff.mp done
    have made : Produces (execute p) {} ⟨u,g,vs⟩ := ran
    exact ⟨_,execute_iff.mp made,(expect_iff.mp validated).1,disjoint made⟩
  · rintro ⟨out,ran,eq,_⟩
    exact ⟨_,bind_iff.mpr ⟨_,_,execute_iff.mpr ran,expect_iff.mpr ⟨eq,rfl⟩⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  AnnexBinding.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexBinding.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexBinding.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem argument {src : String} (ok : Pass strict src) :
    ∃ ts caller chunks p, LexedWith lex strict src ts ∧ source ts = some (caller,chunks) ∧
      AnnexConflict.Decoded (readCode caller) chunks p ∧
      Produces (execute p) {} (result p) ∧ Observed p := by
  obtain ⟨_,ts,p,lexed,parsed,obs⟩ := ok
  obtain ⟨_,_,found,link⟩ := linked parsed
  exact ⟨_,_,_,_,lexed,found,link,canonical p,obs⟩

end JsProof.Test262.AnnexBindingComposition
