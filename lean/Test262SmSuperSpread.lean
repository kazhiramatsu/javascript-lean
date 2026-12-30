import Test262SmSuperSpreadExplicit
import Test262SmSuperSpreadDefault
import Test262Reflexivity

/-!
Compare explicit super spread with a default derived constructor whose source realm has an overridden array iterator. Require exact Script completion and preserve the own iterator replacement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSpread
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Iteration

def initialBase (x : String) (ns : List Nat) (h : Store) := install h x ns.length

def run (x : String) (ns : List Nat) : Family → Option (V × Store)
  | .explicit first second => do
    let p := initial.nodes.length+1
    let h := initialBase x ns initial
    let t ← step p ns h first false
    let u ← step p ns t second true
    pure (.undef,u)
  | .implicit _ child => do
    let p := hidden.nodes.length+1
    let h := initialBase x ns hidden
    let t ← define p h child.name 0
    let (i,u) ← send p (h.nodes.length+1) ns (child.actuals.map num) t
    pure (.object i,u)

inductive Executed (x : String) (ns : List Nat) : Family → V → Store → Prop where
  | explicit :
    Step (initial.nodes.length+1) ns (initialBase x ns initial) first false t →
    Step (initial.nodes.length+1) ns t second true u →
    Executed x ns (.explicit first second) .undef u
  | implicit : Changed →
    Defined (hidden.nodes.length+1) (initialBase x ns hidden) child.name 0 t →
    Sent (hidden.nodes.length+1) ((initialBase x ns hidden).nodes.length+1)
        ns (child.actuals.map num) t i u →
    Executed x ns (.implicit msg child) (.object i) u

theorem run_iff {x ns family v h} : run x ns family = some (v,h) ↔ Executed x ns family v h := by
  constructor
  · intro yes
    cases family with
    | explicit =>
      obtain ⟨_,first,ok⟩ := unpack yes
      obtain ⟨_,second,ret⟩ := unpack ok
      cases ret;exact .explicit (step_iff.mp first) (step_iff.mp second)
    | implicit =>
      obtain ⟨_,decl,ok⟩ := unpack yes
      obtain ⟨⟨_,_⟩,sent,ret⟩ := unpack ok
      cases ret;exact .implicit changed (define_iff.mp decl) (send_iff.mp sent)
  · intro yes
    cases yes with
    | explicit first second =>
      exact repack (step_iff.mpr first) (repack (step_iff.mpr second) rfl)
    | implicit _ decl sent =>
      exact repack (define_iff.mpr decl) (repack (send_iff.mpr sent) rfl)

theorem implicit_result {x ns msg child v h} (exec : Executed x ns (.implicit msg child) v h) :
    ∃ i, v = .object i ∧ Matches (child.actuals.map num) ns ∧
    h.node 4 = some (arrayProto.put symbol (.data (.object poison) true false true)) := by
  cases exec with
  | implicit _ decl sent =>
    obtain ⟨_,eq⟩ := decl
    cases eq
    have first := (TargetSuper.materialized TargetSuper.origin x ns.length hidden).2.2.2.2
    have second := (TargetSuper.materialized
      ⟨hidden.nodes.length+1,some ((hidden.nodes.length+1)-1)⟩ child.name 0
      (initialBase x ns hidden)).2.2.2.2
    exact ⟨_,rfl,sent.forwarded.2.1,sent.preserved.2 4 _ (second _ _ (first _ _ rfl))⟩

def approved (p : Program) := (run p.name p.expected p.family).isSome
def Runs (p : Program) := ∃ v h, Executed p.name p.expected p.family v h

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro yes
    unfold approved at yes
    cases result : run p.name p.expected p.family with
    | none => rw [result] at yes;cases yes
    | some r =>
      obtain ⟨v,h⟩ := r
      exact ⟨v,h,run_iff.mp result⟩
  · rintro ⟨_,_,exec⟩
    unfold approved
    rw [run_iff.mpr exec]
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperSpread
