import Test262SmMethodYieldCalls

/-!
A passing test has all thirty dynamic syntax errors, both resumed property definitions with their intermediate heap snapshots, two strict generator observations and a non-constructor TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodYield
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open GeneratorControl (Flow)

def positive (p : Program) : Option Store := do
  let t ← first SmClassMembers.start p.row
  let u ← single false p.yielded t
  let z ← single true p.returned u
  refuse z p.rejected

def Realized (p : Program) (t : Store) :=
  ∃ a b c, First SmClassMembers.start p.row a ∧ Single false p.yielded a b ∧
    Single true p.returned b c ∧ Refused c t

theorem positive_iff {p t} : positive p = some t ↔ Realized p t := by
  constructor
  · intro ok
    obtain ⟨a,row,ok⟩ := unpack ok
    obtain ⟨b,one,ok⟩ := unpack ok
    obtain ⟨c,two,last⟩ := unpack ok
    exact ⟨a,b,c,first_iff.mp row,single_iff.mp one,single_iff.mp two,refuse_iff.mp last⟩
  · rintro ⟨_,_,_,row,one,two,last⟩
    exact repack (first_iff.mpr row) (repack (single_iff.mpr one)
      (repack (single_iff.mpr two) (refuse_iff.mpr last)))

def approved (p : Program) := p.errors.all SmMethodGrammar.rejected && (positive p).isSome

structure Runs (p : Program) : Prop where
  rejects : ∃ a b, SmMethodGrammar.Errors p.errors HarnessSelf.initial a ∧
    SmIntrinsicError.Checked .typeError a b
  observed : ∃ t, Realized p t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    obtain ⟨scan,run⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,errors,last⟩ := (SmMethodGrammar.errors_iff SmIntrinsicError.initial).mp scan
    refine ⟨⟨a,_,errors,last.checked _⟩,?_⟩
    cases hit : positive p with
    | none => rw [hit] at run;cases run
    | some t => exact ⟨t,positive_iff.mp hit⟩
  · rintro ⟨⟨_,_,errors,_⟩,⟨_,observed⟩⟩
    refine Bool.and_eq_true_iff.mpr ⟨(SmMethodGrammar.errors_iff SmIntrinsicError.initial).mpr ?_,?_⟩
    · exact ⟨_,errors,fun i o hit => errors.effects.2.2.1 i o hit⟩
    · rw [positive_iff.mpr observed];rfl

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


theorem Pass.history (ok : Pass strict source) :
    ∃ ts p h a b c u w z, LexedWith lex strict source ts ∧ parse ts = some p ∧
      p.errors.length = 30 ∧ (∀ s ∈ p.errors, SmMethodGrammar.Fault s) ∧
      Effects h p.row a b c u w z ∧ Inspected z c h.nodes.length p.row.inspect ∧
      Inspected z c h.nodes.length p.row.other := by
  obtain ⟨ts,p,spelled,parsed,⟨_,_,errors,_⟩,_,_,_,_,⟨_,h,_,⟨a,b,c,u,w,z,history,_,_,_,x,y,_⟩,_⟩,_⟩ := ok
  refine ⟨ts,p,h,a,b,c,u,w,z,spelled,parsed,?_,errors.effects.2.2.2,history.effects,x,y⟩
  obtain ⟨_,_,rest⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,batch,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,_,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,_,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,_,rest⟩ := unpack rest
  obtain ⟨_,_,done⟩ := unpack rest
  cases done
  exact SmMethodGrammar.size batch

end JsProof.Test262.SmMethodYield
