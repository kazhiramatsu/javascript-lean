import Test262EvalLexicalExecution
import Test262EvalStrictnessInner

/-!
Every nested declaration is rescanned independently. The optional typeof must reference the actual later declaration. Both eval routes share the fresh lexical environment rule here. The admitted callback introduces no conflicting bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalLexical
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open GeneratorMeta (World fn link hidden)
open EvalResult (Site Engine)
open LexicalInit (Store Chain reserve initialized install access)
open EvalStrictness (reference inherited ctor)

namespace Read

def name : Reader String
  | ⟨.word n,_⟩ :: ts => do
    guard (["outside","xNonStrict","xStrict","C","x"].contains n)
    pure (n,ts)
  | _ => none

def decl : Reader Declaration
  | ⟨.word "class",_⟩ :: ts => do
    let (n,ts) ← name ts
    pure (⟨n,.classDecl⟩,← take [.lc,.rc] ts)
  | ⟨.word "const",_⟩ :: ts => do
    let (n,ts) ← name ts
    pure (⟨n,.constant⟩,← take [.eq,.word "null",.semi] ts)
  | ⟨.word "let",_⟩ :: ts => do
    let (n,ts) ← name ts
    let (v,ts) ← match ts with
      | ⟨.eq,_⟩ :: tail => do
        let (v,tail) ← numberToken tail
        pure (some v,tail)
      | other => pure (none,other)
    pure (⟨n,.mutable v⟩,← take [.semi] ts)
  | _ => none

def nested (directive : Bool) : Reader Body := fun ts => do
  let ts ← LexicalDynamic.skipDirective directive ts
  let (query,ts) ← match ts with
    | ⟨.word "typeof",_⟩ :: ts => do
      let (n,ts) ← name ts
      pure (some n,← take [.semi] ts)
    | other => pure (none,other)
  let (d,ts) ← decl ts
  guard (query = none ∨ query = some d.name)
  pure (⟨directive,query.isSome,d⟩,ts)

end Read

def inner (text : Text) :=
  AnnexConflict.textArgument (Read.nested (EvalStrictness.directive text)) [text]

def decode (text : Text) : Option (EvalResult.Decoded Body) := do
  let p ← inner text
  pure (.body p.directive p)

def engine : Engine Body State := ⟨decode,evaluate⟩

def invoke (s : State) (site : Site) (text : Text) :=
  EvalResult.perform engine true site (.primitive (.text text)) s

def Recovered (text : Text) (p : Body) :=
  AnnexConflict.Decoded (Read.nested (EvalStrictness.directive text)) [text] p

theorem invoke_iff {s site text c t} :
    invoke s site text = some (c,t) ↔
      ∃ p out, inner text = some p ∧ Recovered text p ∧
        evaluate site.direct (site.strict p.directive) p s = some (out,t) ∧
        c = EvalResult.transfer out := by
  constructor
  · intro ok
    unfold invoke EvalResult.perform at ok
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨parsed,shape,ok⟩ := unpack ok
    obtain ⟨p,read,shape⟩ := unpack shape
    cases shape
    obtain ⟨⟨out,u⟩,inside,ok⟩ := unpack ok
    cases ok
    exact ⟨p,out,read,AnnexConflict.text_sound read,inside,rfl⟩
  · rintro ⟨p,out,read,_,inside,rfl⟩
    exact EvalResult.completed (site := site) (e := engine) (repack read rfl) inside

theorem invokes {text flag d} (read : inner text = some ⟨flag,false,d⟩) (s site) :
    invoke s site text = some (EvalResult.transfer (raw flag),leave s (initializedState s d)) :=
  invoke_iff.mpr ⟨_,_,read,AnnexConflict.text_sound read,normal ..,rfl⟩

theorem premature {text flag d} (read : inner text = some ⟨flag,true,d⟩) (s site) :
    invoke s site text = some ((fail (enter s d)).1,leave s (fail (enter s d)).2) :=
  invoke_iff.mpr ⟨_,_,read,AnnexConflict.text_sound read,(early ..).1,rfl⟩

end JsProof.Test262.EvalLexical
