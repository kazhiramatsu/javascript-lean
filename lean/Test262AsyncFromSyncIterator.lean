import Test262AsyncFromSyncSyntax

/-!
Complete iterator and delegation productions. Sync generator return
and throw are inherited methods. A missing method in a literal iterator
does not acquire those generator prototype methods.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
def readExtra (hasError : Bool) (m : Method) (ts : Tokens) :
    Option (Iterator × Tokens) := do
  match take [.comma] ts with
  | none => pure (⟨m,.absent,.absent⟩,← take [.rc] ts)
  | some ts =>
    match take [.rc] ts with
    | some ts => pure (⟨m,.absent,.absent⟩,ts)
    | none =>
      match readMethod hasError "return" ts with
      | some (leave,ts) => pure (⟨m,leave,.absent⟩,← endObject ts)
      | none =>
        let (raise,ts) ← readMethod hasError "throw" ts
        pure (⟨m,.absent,raise⟩,← endObject ts)

def readObject (hasError : Bool) (ts : Tokens) : Option (Iterator × Tokens) := do
  let ts ← take [.word "var",.word "obj",.eq,.lc,
    .lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc] ts
  let ts ← take [.lc] (← start "return" ts)
  let (m,ts) ← readMethod hasError "next" ts
  let (iter,ts) ← readExtra hasError m ts
  pure (iter,← finish (← endObject (← endFunction ts)))

def syncGenerator (m : Method) (resume : Option Method := none) : Generator :=
  ⟨⟨m,.object (.values true .argument),.throwArgument⟩,false,resume⟩

def generatorEnd := Method.object (.values true (.plain .undef))

/-- The source can yield once. A subsequent next reaches either normal
    completion or the explicit throw, whereas a return or throw request
    interrupts at the yield. The dead yield after throw is still parsed. -/
def readGenerator (hasError : Bool) (ts : Tokens) : Option (Generator × Tokens) := do
  let ts ← take [.word "function",.star,.word "g",.lp,.rp,.lc] ts
  match take [.rc] ts with
  | some ts => pure (syncGenerator generatorEnd,ts)
  | none =>
    match throwSaved hasError ts with
    | some ts => pure (syncGenerator (.callThrows .saved),← endFunction ts)
    | none =>
      let (value,ts) ← readWrapper (← start "yield" ts)
      let m := Method.object (.values false value)
      let ts ← finish ts
      match take [.rc] ts with
      | some ts => pure (syncGenerator m (some generatorEnd),ts)
      | none =>
        let ts ← finish (← throwTest [] ts)
        let (_,ts) ← numberToken (← start "yield" ts)
        pure (syncGenerator m (some (.callThrows .testError)),← endFunction ts)

def readDelegate (callG : Bool) (g : Generator) (ts : Tokens) :
    Option (Generator × Tokens) := do
  let ts ← take [.word "function",.star,.word "asyncg",.lp,.rp,.lc] (← start "async" ts)
  let (returning,ts) ← match start "return" ts with
    | some ts => pure (true,ts)
    | none => pure (false,ts)
  let ts ← take [.star] (← start "yield" ts)
  let ts ← take (if callG then [.word "g",.lp,.rp] else [.word "obj"]) ts
  pure ({g with returning},← endFunction ts)

def readSource (hasError : Bool) (ts : Tokens) : Option (Generator × Tokens) := do
  match readGenerator hasError ts with
  | some (g,ts) => readDelegate true g ts
  | none =>
    let (iter,ts) ← readObject hasError ts
    readDelegate false {iter} ts

theorem interrupted (v : Wrapper) (e : Payload) (arg : Option Payload) :
    let g := syncGenerator (.object (.values false v)) (some (.callThrows e))
    let i := g.iterator .suspendedYield
    (adapter i ⟨.next,arg⟩).result = .reject e ∧
    (adapter i ⟨.raise,arg⟩).result = .reject (arg.getD .undef) ∧
    (adapter i ⟨.leave,arg⟩).result = .item (arg.getD .undef) true := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncFromSync
