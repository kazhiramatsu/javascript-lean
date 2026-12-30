import Test262SmTargetDefaultsScope

/-!
Top-level and nested declarations and their evaluated copies are paired with the raw Script on the host that makes source text available.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetDefaults
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal Definition stringify)
open GeneratorMeta (ascii unpack guarded repack V key flag num str fn hidden)
open FunctionNew (Store deny ordinary ordinaryFunction ordinaryPrototype)
open CallTarget (Frame getNewTarget)

def approved (p : Program) := p.root.ok && p.inner.ok

structure Runs (p : Program) : Prop where
  assembly : ∃ i f h j wrapper t, Made initial p.root.definition.params.id 1 i f h ∧
    Made h p.wrapper 0 j wrapper t ∧
    ∀ strict, ∃ m u v, Round strict [] p.root i f t m ∧ Nested strict p.inner j wrapper m u v

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨a,b⟩
    have first := made initial p.root.definition.params.id 1
    have second := made (ordinary initial p.root.definition.params.id 1).2 p.wrapper 0
    have start := ready.kept (first.extendsBefore.trans second.extendsBefore)
    refine ⟨⟨_,_,_,_,_,_,first,second,?_⟩⟩
    intro strict
    obtain ⟨m,ran⟩ := (round_iff (strict:=strict) (outer:=[])
      (first.binding.kept second.extendsBefore) start).mp a
    obtain ⟨u,v,nested⟩ := (nested_iff (strict:=strict)
      (start.kept ran.extended) (second.binding.kept ran.extended)).mp b
    exact ⟨_,_,_,ran,nested⟩
  · intro ok
    obtain ⟨i,f,h,j,wrapper,t,first,second,each⟩ := ok.assembly
    have start := ready.kept (first.extendsBefore.trans second.extendsBefore)
    obtain ⟨m,u,v,ran,nested⟩ := each false
    exact ⟨(round_iff (first.binding.kept second.extendsBefore) start).mpr ⟨_,ran⟩,
      (nested_iff (start.kept ran.extended) (second.binding.kept ran.extended)).mpr ⟨_,_,nested⟩⟩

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


theorem Pass.sources (ok : Pass strict effective) :
    ∃ header body s p, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Negative.ascii (bytes body) = true ∧ AsyncSourceText.Scanned false (bytes body) s ∧
    s.render = (bytes body).map Char.toNat ∧ parse s = some p ∧
    Occurs s p.root.definition ∧ Occurs s p.inner.definition ∧
    Parsed (wrapped p.root.definition) p.root.definition ∧
    Parsed (wrapped p.inner.definition) p.inner.definition ∧ Runs p := by
  obtain ⟨s,p,⟨hdr,body,bind,comment,tokens⟩,parsed,ran⟩ := ok
  obtain ⟨ascii,scan,spelling⟩ := AsyncSourceText.lex_lossless tokens
  obtain ⟨_,_,_,_,_,_,_,_,each⟩ := ran.assembly
  obtain ⟨_,_,_,root,nested⟩ := each strict
  obtain ⟨_,_,_,_,_,copy,_⟩ := root.sequence
  obtain ⟨_,_,_,_,inner⟩ := nested.call.localBinding
  obtain ⟨_,_,_,_,_,nestedCopy,_⟩ := inner.sequence
  exact ⟨hdr,body,s,p,bind,comment,ascii,scan,spelling,parsed,(members parsed).1,
    (members parsed).2,copy.2.2.1,nestedCopy.2.2.1,ran⟩

end JsProof.Test262.SmTargetDefaults
