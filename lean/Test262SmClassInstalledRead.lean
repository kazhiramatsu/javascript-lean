import Test262SmClassInstalledSyntax

/-!
The assertion body distinguishes prototype, constructor and freshly constructed instance receivers. The two descriptors passed to deepEqual are distinct reads. Arrow restrictions and contiguous spread punctuation are delegated to the existing scanners.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

def vars : List Lexeme := declarations.flatMap fun s => [Lexeme.word "var",.word s.cell,.semi]
def resetTokens : List Lexeme := declarations.flatMap fun s =>
  [Lexeme.word s.cell,.eq,.word "false",.semi]

def compareTo (expr value : List Lexeme) : List Lexeme :=
  [Lexeme.word "assert",.dot,.word "sameValue",.lp] ++ expr ++ [Lexeme.comma] ++ value ++
    [Lexeme.rp,.semi]

def deepTokens (a b : List Lexeme) : List Lexeme :=
  [Lexeme.word "assert",.dot,.word "deepEqual",.lp] ++ a ++ [Lexeme.comma] ++ b ++
    [Lexeme.rp,.semi]

def newObject : List Lexeme := [.word "new",.word "a",.lp,.rp]
def base : List Lexeme := [.word "a",.dot,.word "prototype"]

def descriptor (target : List Lexeme) (s : Slot) : List Lexeme :=
  [Lexeme.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ++ target ++
    [Lexeme.comma,.str (ascii s.label),.rp]

def before : Slot → List Lexeme
  | .method => compareTo
      ([Lexeme.word "Object",.dot,.word "getPrototypeOf",.lp] ++ base ++ [Lexeme.rp])
      [.word "Object",.dot,.word "prototype"]
  | s => if s.shared then compareTo (descriptor newObject s) [.word "undefined"] else []

def getDescriptor (s : Slot) : List Lexeme :=
  [Lexeme.word "var",.word s.desc,.eq] ++
    descriptor (if s.shared then [.word "a"] else base) s ++ [Lexeme.semi]

def attributes (s : Slot) : List Lexeme :=
  let attr := fun (x v : String) => compareTo [.word s.desc,.dot,.word x] [.word v]
  let flags := attr "configurable" "true" ++ attr "enumerable" "false"
  let write := attr "writable" "true"
  match s with
  | .ctor | .method => write ++ flags
  | .staticMethod => flags ++ write
  | _ => flags

def callTokens (s : Slot) := [Lexeme.word s.desc,.dot,.word s.part]

def invoke (s : Slot) : List Lexeme :=
  let ctor : List Lexeme := if s = .ctor then [.word "new"] else []
  ctor ++ callTokens s ++ [Lexeme.lp,.rp,.semi]

def compareFlag (s : Slot) := compareTo [.word s.cell] [.word "true"]

def check (s : Slot) (t : Tokens) : Option Tokens := do
  let t ← take (before s ++ getDescriptor s ++ attributes s ++ invoke s) t
  let t ← if s.challenge then do
    let t ← take [.word "new"] (← SmClassPrototype.throws t)
    take (callTokens s ++ [Lexeme.rp,.semi]) t
  else pure t
  let t ← take (compareFlag s) t
  if s = .setter then take (deepTokens [.word s.desc] (descriptor base s)) t else pure t

def checks : List Slot → Tokens → Option Tokens
  | [],t => some t
  | s::ss,t => do checks ss (← check s t)

def parse (t : Tokens) : Option Program := do
  let t ← take vars t
  let (first,t) ← code (← take [.word "class",.word "testClass"] t)
  let t ← take [.word "for",.lp,.word "let",.word "a",.word "of",.lb,.word "testClass",.comma,
      .word "class"] t
  let (second,t) ← code t
  let t ← take [.rb,.rp,.lc] t
  let t ← same (← checks order (← take resetTokens t))
  let t ← take [.lb,SmSuperSpread.dots] t
  let t ← take [.rb,.dot,.word "join",.lp,.rp,.comma] (← take newObject t)
  let (answer,t) ← textToken t
  let t ← take [.rc] (← endCheck t)
  guard t.isEmpty
  pure ⟨first,second,answer⟩

end JsProof.Test262.SmClassInstalled
