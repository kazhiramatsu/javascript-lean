import Test262ReferenceFieldsEffects
import Test262ReferenceDeleteRead

/-!
Ordinary locals and property keys are drawn from separate finite vocabularies. A bracketed bare identifier is outside this reader. Literal eval is a property key and never a declaration, reference or dynamic call. All suffix tokens and diagnostics must be consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceFields
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open ComputedReserved.Read (take)
open RelationOrder.Read (string word notEqual)
open ReferenceDelete.Read (diagnostic semi)

abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

namespace Read

def localName (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  guard (["__obj","__map","foo","foo__","o","_8_7_2_8","obj","objRef","n","m"].contains x)
  pure (x,t)

def fields := ["shape","propFoo","prop","b","oneProperty","age","eval","5","6"]

def label : Tokens → Option (Label × Tokens)
  | .standard ⟨.word x,_⟩::t => do
    guard (fields.contains x)
    pure (.direct x,t)
  | .standard ⟨.str s,_⟩::t => do
    guard ((fields.map ascii).contains s)
    pure (.computed s,t)
  | .standard ⟨.number 5,_⟩::t => some (.index .five,t)
  | .standard ⟨.number 6,_⟩::t => some (.index .six,t)
  | _ => none

def keyExpr : Tokens → Option (Label × Tokens)
  | .standard ⟨.dot,_⟩::t => do
    let (.direct x,t) ← label t | none
    pure (.direct x,t)
  | .standard ⟨.lb,_⟩::t => do
    let (l,t) ← label t
    match l with
    | .direct _ => none
    | _ => pure (l,← take [.rb] t)
  | _ => none

def spelling : Label → List Runtime.Lexeme
  | .direct x => [.dot,.word x]
  | .computed s => [.lb,.str s,.rb]
  | .index d => [.lb,.number d.n,.rb]

def value : Tokens → Option (V × Tokens)
  | .standard ⟨.number n,_⟩::t => do
    guard (n ≤ 100)
    pure (num n,t)
  | .standard ⟨.minus,_⟩::.standard ⟨.number 1,_⟩::t =>
    some (.primitive (.number (Values.Number.ofNat 1).negate),t)
  | .standard ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | .standard ⟨.word "true",_⟩::t => some (flag true,t)
  | .standard ⟨.word "false",_⟩::t => some (flag false,t)
  | .standard ⟨.word "undefined",_⟩::t => some (.undef,t)
  | _ => none

def entries : Nat → Tokens → Option (List (Label × V) × Tokens)
  | _,.standard ⟨.rc,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (k,t) ← label t
    let (v,t) ← value (← take [.colon] t)
    match t with
    | .standard ⟨.rc,_⟩::t => pure ([(k,v)],t)
    | .standard ⟨.comma,_⟩::t =>
      let (xs,t) ← entries n t
      pure ((k,v)::xs,t)
    | _ => none

def initializer : Tokens → Option (Init × Tokens)
  | .standard ⟨.lc,_⟩::t => do
    let (xs,t) ← entries 8 t
    pure (.object xs,t)
  | .standard ⟨.word "new",_⟩::.standard ⟨.word "FooObj",_⟩::t => some (.instance,t)
  | .standard ⟨.word "new",_⟩::t => do pure (.plain,← take [.word "Object",.lp,.rp] t)
  | ts => do
    let (x,t) ← localName ts
    pure (.alias x,t)

def definition : Tokens → Option (Command × Tokens)
  | .standard ⟨.word "FooObj",_⟩::t => do
    pure (.functionDecl .empty,← take [.lp,.rp,.lc,.rc,.semi] t)
  | t => do
    pure (.functionDecl .age,← take [.word "populateAge",.lp,.word "person",.rp,.lc,
      .word "person",.dot,.word "age",.eq,.number 50,.semi,.rc] t)

def root : Tokens → Option (Root × Tokens)
  | .standard ⟨.word "FooObj",_⟩::t => do
    pure (.proto,← take [.dot,.word "prototype"] t)
  | ts => do
    let (x,t) ← localName ts
    pure (.name x,t)

def test : Tokens → Option (Check × Tokens)
  | .standard ⟨.word "typeof",_⟩::t => do
    let (x,t) ← localName t
    let (v,t) ← string (← notEqual t)
    pure (.typeName x v,← diagnostic [.plus,.lp,.word "typeof",.word x,.rp] t)
  | ts => do
    let (x,t) ← localName ts
    let (k,t) ← keyExpr t
    let (v,t) ← value (← notEqual t)
    let text := [.plus,.lp,.word x] ++ spelling k ++ [.rp]
    pure (.member x k v false,← diagnostic text t)

def optional : Tokens → Tokens
  | .standard ⟨.semi,_⟩::t => t
  | t => t

def command : Tokens → Option (Command × Tokens)
  | .standard ⟨.word "function",_⟩::t => definition t
  | .standard ⟨.word "var",_⟩::t => do
    let (x,t) ← localName t
    let (rhs,t) ← initializer (← take [.eq] t)
    pure (.variableDecl x rhs,← semi t)
  | .standard ⟨.word "if",_⟩::t => do
    let (x,t) ← test (← take [.lp] t)
    pure (.test x,optional t)
  | .standard ⟨.word "assert",_⟩::t => do
    let (x,t) ← localName (← take [.dot,.word "sameValue",.lp] t)
    let (k,t) ← keyExpr t
    let (v,t) ← value (← take [.comma] t)
    let (_,t) ← string (← take [.comma] t)
    pure (.test (.member x k v true),← take [.rp,.semi] t)
  | .standard ⟨.word "populateAge",_⟩::t => do
    let (x,t) ← localName (← take [.lp] t)
    pure (.call x,← take [.rp,.semi] t)
  | ts => do
    let (base,t) ← root ts
    let (k,t) ← keyExpr t
    let (v,t) ← value (← take [.eq] t)
    pure (.member base k v,← semi t)

def commands : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (cmd,t) ← command t
    pure (cmd::(← commands n t))

def observed : Command → Bool
  | .variableDecl _ (.object (_::_)) | .test _ => true
  | _ => false

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.commands 16 ts
  guard (p.any Read.observed)
  pure p

theorem parse_iff : parse ts = some p ↔ Read.commands 16 ts = some p ∧ p.any Read.observed = true := by
  constructor
  · intro ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,guarded,ok⟩ := unpack ok
    cases ok
    exact ⟨read,allowed guarded⟩
  · rintro ⟨read,guarded⟩
    exact repack read (repack (permit guarded) rfl)

end JsProof.Test262.ReferenceFields
