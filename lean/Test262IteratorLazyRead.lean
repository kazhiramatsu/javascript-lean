import Test262IteratorLazyTerms

/-! A shared receiver is parsed before method declarations. A local
receiver must instead be constructed in the innermost block. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorLazy
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open IteratorClosure (observe declareIterator)

abbrev lexAll := IteratorAdapt.lexAll

def shared (cls : String) (scope : List String) (ts : Input) :
    Option (Option String × Input) := do
  match ts with
  | .word "const" :: .word _ :: .eq :: .word "new" :: _ =>
    let (name,t) ← declareIterator cls scope ts
    return (some name,t)
  | _ => return (none,ts)

def assertion (err : Option String) (it fn : String) (arg : Option String) (ts : Input) :
    Option (Bool × Input) := do
  let .word ctor :: t ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (ctor == "TypeError" || err == some ctor)
  let t ← consume [.comma,.lp,.rp,.arrow,.word fn,.lp,.word it,.rp,.dot,.word "next",.lp] t
  let t ← match arg with
    | none => some t
    | some x => consume [.word x] t
  return (ctor != "TypeError",← PrototypeGlobals.finish (← consume [.rp] t))

def parseClass (err : Option String) (ts : Input) : Option Program := do
  let .word "class" :: .word cls :: t := ts | none
  guard (distinct (cls::err.toList))
  let (body,t) ← failure err (← consume [.word "extends",.word "Iterator",.lc,.word "next",.lp] t)
  let (f,t) ← field t
  let (it,t) ← shared cls err.toList t
  let scope := cls :: err.toList ++ it.toList
  let ((name,actions),t) ← declaration scope t
  let (fn,t) ← outer scope name t
  let (arg,t) ← inner (fn::name::scope) t
  let (x,t) ← match it with
    | some x => do guard arg.isNone; some (x,t)
    | none => declareIterator cls (fn::name::err.toList ++ (arg.map Prod.fst).toList) t
  let (pre,t) ← observe x t
  let (custom,t) ← assertion err x fn (arg.map Prod.fst) t
  let (post,t) ← observe x t
  let [] ← consume (if arg.isSome then [.rc,.rc] else [.rc]) t | none
  return ⟨⟨body,f,pre,custom,post⟩,it.isSome,actions,arg.map Prod.snd⟩

def decode : Input → Option Program
  | .word "class" :: .word cls :: .word "extends" :: .word "Error" :: .lc :: .rc :: t =>
    parseClass (some cls) t
  | ts => parseClass none ts

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorLazy
