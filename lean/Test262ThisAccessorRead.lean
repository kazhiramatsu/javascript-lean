import Test262ThisAccessorRun

/-!
Literal accessors and descriptors are parsed separately. The script's own directive and the getter or setter directive both survive the read. The numeric path permits only inherited x on an integer literal. No user key can shadow a conversion hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisAccessor
open GeneratorMeta (V key ascii num str flag unpack repack)
open ObjectBox (World Brand realm put initial)
open Objects (ObjectId Object Descriptor Key)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take start textToken numberToken booleanToken finish)
open ThisForward (Reader directive optionalMessage finishIf)

abbrev lex := ThisForward.lex

def initializeX : Reader Nat := fun ts => do
  let (n,t) ← numberToken (← take [.word "var",.word "x",.eq] ts)
  pure (n,← take [.semi] t)

def beginBody (kind : String) (literal : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word kind] ts
  if literal then pure t else take [.colon,.word "function"] t

def endSource (literal : Bool) (ts : Tokens) : Option Tokens :=
  if literal then finish ts else take [.rp,.semi] ts

def readGetter (literal : Bool) : Reader Bool := fun ts => do
  let t ← beginBody "get" literal ts
  let t ← if literal then take [.word "foo"] t else some t
  let (mode,t) ← directive (← take [.lp,.rp,.lc] t)
  let t ← take [.word "this",.semi,.rc,.rc] (← start "return" t)
  pure (mode,← endSource literal t)

def readSetter (literal : Bool) : Reader (Bool × Nat) := fun ts => do
  let t ← beginBody "set" literal ts
  let t ← if literal then take [.word "foo"] t else some t
  let (mode,t) ← directive (← take [.lp,.word "stuff",.rp,.lc] t)
  let t ← take [.word "x",.eq,.word "this",.semi,.rc,.rc] t
  let t ← endSource literal t
  let (n,t) ← numberToken (← take [.word "o",.dot,.word "foo",.eq] t)
  pure ((mode,n),← take [.semi] t)

def watch (op : Op) : Reader Bool := fun ts => do
  let expression := match op with
    | .read => [Lexeme.word "o",.dot,.word "foo"]
    | .write .. => [.word "x"]
  match ts with
  | ⟨.word "if",_⟩::⟨.lp,_⟩::rest => do
    let t ← take [.word "!==",.word "o"] (← take expression rest)
    pure (true,← finishIf t)
  | _ => do
    let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
    let t ← take [.comma,.word "o"] (← take expression t)
    pure (false,← take [.rp,.semi] (optionalMessage t))

def sourceBody (script literal : Bool) (old : Option Nat) : Reader Program := fun ts => do
  let ((mode,op),t) ← match old with
    | none => do
      let (mode,t) ← readGetter literal ts
      pure ((mode,Op.read),t)
    | some n => do
      let ((mode,k),t) ← readSetter literal ts
      pure ((mode,Op.write n k),t)
  let (guarded,t) ← watch op t
  pure (⟨script,mode,.own (if literal then .literal else .define) op guarded⟩,t)

def literalForm (script : Bool) : Reader Program := fun ts => do
  let (old,t) := match initializeX ts with
    | some (n,t) => (some n,t)
    | none => (none,ts)
  let t ← take [.word "var",.word "o",.eq,.lc] t
  sourceBody script true old t

def defineFoo (script : Bool) : Reader Program := fun ts => do
  let t ← take [.word "var",.word "o",.eq,.lc,.rc,.semi] ts
  let (old,t) := match initializeX t with
    | some (n,t) => (some n,t)
    | none => (none,t)
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "o",.comma,
    .str (ascii "foo"),.comma,.lc] t
  sourceBody script false old t

def baseNumber : Reader Nat := fun ts => do
  let (n,t) ← numberToken (← take [.lp] ts)
  pure (n,← take [.rp,.dot,.word "x"] t)

def relation : Reader (Nat × Compare)
  | ⟨.word "typeof",_⟩::ts => do
    let (i,t) ← baseNumber ts
    pure ((i,.byType),t)
  | ts => do
    let (i,t) ← baseNumber ts
    match t with
    | ⟨.same,_⟩::rest => do
      let (n,t) ← numberToken rest
      pure ((i,.strict n),t)
    | ⟨.word "==",_⟩::rest => do
      let (n,t) ← numberToken rest
      pure ((i,.loose n),t)
    | _ => none

def expected : Reader Expected
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ts => do
    let (b,t) ← booleanToken ts
    pure (.flag b,t)

def query : Reader Query
  | ⟨.word "assert",_⟩::⟨.lp,_⟩::ts => do
    let ((i,op),t) ← relation ts
    pure (⟨i,op,.flag true⟩,← take [.rp,.semi] (optionalMessage t))
  | ts => do
    let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
    let ((i,op),t) ← relation t
    let (v,t) ← expected (← take [.comma] t)
    pure (⟨i,op,v⟩,← take [.rp,.semi] (optionalMessage t))

def loop : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t::ts => do
    let (q,rest) ← query (t::ts)
    pure (q::(← loop n rest))

def inherited (script : Bool) : Reader Program := fun ts => do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma,.str (ascii "x"),.comma,.lc] ts
  let (mode,t) ← readGetter false t
  let (first,t) ← query t
  pure (⟨script,mode,.numeric first (← loop t.length t)⟩,[])

def readProgram : Reader Program := fun ts => do
  let (script,t) ← directive ts
  literalForm script t <|> defineFoo script t <|> inherited script t

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.ThisAccessor
