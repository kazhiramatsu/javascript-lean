import FlowEvalLexicalCheck
import Test262EvalLexicalSequence

/-!
Run the four eval calls against the same state. Both absence checks
execute typeof and the throwing read on the restored chain. Earlier
bindings are checked through the current store. The two exceptions must
refer to distinct objects and the outer binding must survive all calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalLexicalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store functions)
open EvalLexical (State Declaration Kind enter leave select)
variable {s t u : State} {caller strict direct flag : Bool} {v e : V}
  {d : Declaration} {name : String}
open EvalLexical (Body initializedState boundValue raw inner)
variable {text : Text} {site : EvalResult.Site} {out : EvalResult.Completion}
open EvalLexical (Request Called Premature Family)
open EvalStrictness (inherited ctor)
variable {q : Request} {family : Family}
open EvalLexical (Missing Observed)
variable {p : EvalLexical.Sequence}


def missing (caller : Bool) (name : String) : Code State V :=
  .read fun s =>
    (LexicalInitComposition.resolve (select name s.active)).bind fun addr =>
      require (addr = none) <|
        (observe caller true name).bind fun result =>
          require (result = .normal (str "undefined")) <|
            catchError (observe caller false name)

theorem missing_iff : Trace (missing caller name) s e t ↔ Missing s caller name e t := by
  rw [missing,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,←Flow.VM.execution_iff]
  constructor
  · intro run
    obtain ⟨addr,u,find,rest⟩ := bind_iff.mp run
    rw [Trace,trace_iff,LexicalInitComposition.resolve_eq,Option.some.injEq,Prod.mk.injEq] at find
    obtain ⟨rfl,rfl⟩ := find
    obtain ⟨absent,rest⟩ := required.mp rest
    obtain ⟨c,mid,query,read⟩ := bind_iff.mp rest
    obtain ⟨rfl,caught⟩ := required.mp read
    cases (AnnexEvalComposition.unique query
      (observe_iff.mpr (EvalLexical.typeOf_missing caller absent).1)).2
    obtain ⟨thrown,ok⟩ := catchError_iff.mp caught
    exact ⟨absent,observe_iff.mp query,observe_iff.mp thrown,ok⟩
  · intro w
    refine bind_iff.mpr ⟨none,s,trace_iff.mpr ?_,required.mpr ⟨rfl,bind_iff.mpr
      ⟨_,_,observe_iff.mpr w.query,required.mpr ⟨rfl,catchError_iff.mpr
        ⟨observe_iff.mpr w.thrown,w.comparison⟩⟩⟩⟩⟩
    rw [LexicalInitComposition.resolve_eq,w.unresolved]

def retained (p : EvalLexical.Sequence) : Code State Unit :=
  (memory.lift id (LexicalInitComposition.cell 0)).bind fun cell =>
    require (cell = some ⟨p.outer.kind.fixed,.initialized (boundValue {} p.outer)⟩) (.done ())

theorem retained_iff : Trace (retained p) s () t ↔
    LexicalInit.lookup 0 s.memory = some ⟨p.outer.kind.fixed,.initialized (boundValue {} p.outer)⟩
      ∧ s = t := by
  rw [retained,Trace,trace_iff,sequence,lift_eq,LexicalInitComposition.cell_eq]
  dsimp only [Option.map,Bind.bind,Option.bind,id]
  rw [memory.put_read]
  dsimp only [memory,projection]
  rw [←trace_iff]
  exact (required (p := LexicalInit.lookup 0 s.memory =
    some ⟨p.outer.kind.fixed,.initialized (boundValue {} p.outer)⟩) (x := .done ())
    (s := s) (a := ()) (t := t)).trans (and_congr Iff.rfl (done_iff.trans (and_iff_right rfl)))

def suffix (caller : Bool) (p : EvalLexical.Sequence) : Code State Unit :=
  (call caller p.kind "xNonStrict" false p.standalone).bind fun _ =>
    (missing caller "xNonStrict").bind fun e =>
      (call caller p.kind "xStrict" true p.standaloneDirective).bind fun _ =>
        (missing caller "xStrict").bind fun later => require (e ≠ later) (retained p)

theorem suffix_iff : Trace (suffix caller p) s () t ↔
    (∃ c e d f later,
      Called caller s p.kind "xNonStrict" false p.standalone c ∧
      Missing c caller "xNonStrict" e d ∧
      Called caller d p.kind "xStrict" true p.standaloneDirective f ∧
      Missing f caller "xStrict" later t ∧ e ≠ later) ∧
    LexicalInit.lookup 0 t.memory =
      some ⟨p.outer.kind.fixed,.initialized (boundValue {} p.outer)⟩ := by
  rw [suffix,then_iff]
  constructor
  · rintro ⟨c,one,tail⟩
    obtain ⟨e,d,first,tail⟩ := bind_iff.mp tail
    obtain ⟨f,two,tail⟩ := then_iff.mp tail
    obtain ⟨later,u,last,done⟩ := bind_iff.mp tail
    obtain ⟨different,ok⟩ := required.mp done
    obtain ⟨kept,rfl⟩ := retained_iff.mp ok
    exact ⟨⟨c,e,d,f,later,call_iff.mp one,missing_iff.mp first,call_iff.mp two,
      missing_iff.mp last,different⟩,kept⟩
  · rintro ⟨⟨c,e,d,f,later,one,first,two,last,different⟩,kept⟩
    exact ⟨_,call_iff.mpr one,bind_iff.mpr ⟨_,_,missing_iff.mpr first,then_iff.mpr
      ⟨_,call_iff.mpr two,bind_iff.mpr ⟨_,_,missing_iff.mpr last,
        required.mpr ⟨different,retained_iff.mpr ⟨kept,rfl⟩⟩⟩⟩⟩⟩

def run (caller : Bool) (p : EvalLexical.Sequence) : Code State Unit :=
  (establish p.outer).bind fun _ =>
    (call caller p.kind p.outer.name false p.shadow).bind fun _ =>
      (call caller p.kind p.outer.name true p.shadowDirective).bind fun _ => suffix caller p

theorem run_iff : Trace (run caller p) {} () t ↔ Observed caller p t := by
  rw [run,then_iff]
  constructor
  · rintro ⟨prior,setup,tail⟩
    have first : prior = p.first := (AnnexEvalComposition.unique setup (establishes ..)).2
    subst prior
    obtain ⟨a,one,tail⟩ := then_iff.mp tail
    obtain ⟨b,two,finish⟩ := then_iff.mp tail
    obtain ⟨⟨c,e,d,f,later,rest⟩,kept⟩ := suffix_iff.mp finish
    exact ⟨EvalLexical.establishes ..,⟨a,b,c,e,d,f,later,call_iff.mp one,call_iff.mp two,rest⟩,kept⟩
  · rintro ⟨_,⟨a,b,c,e,d,f,later,one,two,rest⟩,kept⟩
    exact ⟨p.first,establishes ..,then_iff.mpr ⟨a,call_iff.mpr one,then_iff.mpr
      ⟨b,call_iff.mpr two,suffix_iff.mpr ⟨⟨c,e,d,f,later,rest⟩,kept⟩⟩⟩⟩

theorem outer_binding (hit : Trace (run caller p) {} () t) :
    Trace (observe caller false p.outer.name) t (.normal (boundValue {} p.outer)) t ∧
      t.next = 5 := by
  obtain ⟨read,count⟩ := (run_iff.mp hit).outer_binding
  exact ⟨observe_iff.mpr read,count⟩

end JsProof.Test262.EvalLexicalComposition
