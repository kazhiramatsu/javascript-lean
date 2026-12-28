import Test262ChainKeyProgram

/-!
The identifier probes check absent and present data before and after consecutive assignments. Computed probes parse all comma operands, expected values and message strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainKey
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (State World fetch put fresh record initial keyOf data writeNew Ops Link run Runs run_iff)

namespace Read
open ChainFlow.Read (beginConst head)

def pair : Reader (Nat × Nat) := fun ts => do
  let (a,t) ← numberToken (← take [.lb] ts)
  let (b,t) ← numberToken (← take [.comma] t)
  pure ((a,b),← take [.rb] t)

def arrayDecl : Reader (Nat × Nat) := fun ts => do
  let (ns,t) ← pair (← beginConst "arr" ts)
  pure (ns,← take [.semi] t)

def assign (name : String) : Reader Operation := fun ts => do
  let t ← take [.word "obj",.dot,.word name,.eq] ts
  let (v,t) ← numberToken t
  pure (.assign name v,← take [.semi] t)

def field (optional : Bool) (name : String) : Part :=
  .next optional (.index ⟨[],.lit (.text (ascii name))⟩)

def named (target name : String) : Reader Operation := fun ts => do
  let t ← take [.word target,Optional.link,.word name,.comma] (← head ts)
  let (e,t) ← ValueChoice.Read.data t
  pure (.test ⟨target,[field true name],e,none⟩,← take [.rp,.semi] t)

def three (what : Reader Operation) : Reader (List Operation) := fun ts => do
  let (x,t) ← what ts
  let (y,t) ← what t
  let (z,t) ← what t
  pure ([x,y,z],t)

def update (name : String) : Reader (List Operation) := fun ts => do
  let (a,t) ← named "obj" name ts
  let (op,t) ← assign name t
  let (b,t) ← named "obj" name t
  pure ([a,op,b],t)

def objectHead : Reader Text := fun ts => do
  textToken (← take [.lc,.word "a",.colon] (← beginConst "obj" ts))

/-- The names checked here are decoded, not matched on their raw
source spellings. Other names, including prototype members, fail. -/
def escaped : Reader Program := fun ts => do
  let ((x,y),t) ← arrayDecl ts
  let (s,t) ← objectHead t
  let (a,t) ← three (named "obj" "a") (← take [.rc,.semi] t)
  let (b,t) ← named "obj" "b" t
  let (c,t) ← named "obj" "b" t
  let (d,t) ← three (named "arr" "length") t
  let (e,t) ← update "$" t
  let (f,t) ← update "_" t
  pure (⟨.escaped x y s,a ++ [b,c] ++ d ++ e ++ f⟩,t)

def decimal : Reader (Nat × Nat)
  | ⟨.tenths w d,_⟩::t => some ((w,d),t)
  | _ => none

def term : Reader Term
  | ⟨.number a,_⟩::⟨.word "/",_⟩::⟨.number b,_⟩::t => some (.divide a b,t)
  | ⟨.number n,_⟩::t => some (.lit (.number (.ofNat n)),t)
  | ⟨.tenths w d,_⟩::t => some (.decimal w d,t)
  | ⟨.word "$",_⟩::t => some (.localName "$",t)
  | ⟨.word "NaN",_⟩::t => some (.lit (.number .nan),t)
  | ⟨.word "undefined",_⟩::t => some (.lit .undef,t)
  | ⟨.word "null",_⟩::t => some (.lit .null,t)
  | ⟨.word "true",_⟩::t => some (.lit (.flag true),t)
  | ⟨.str [36],_⟩::t => some (.lit (.text [36]),t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.empty,t)
  | _ => none

def comma : Nat → Reader KeyExpr
  | 0,_ => none
  | n+1,ts => do
    let (e,t) ← term ts
    match take [.comma] t with
    | none => pure (⟨[],e⟩,t)
    | some t =>
      let (es,u) ← comma n t
      pure (⟨e::es.discarded,es.last⟩,u)

def keyed (base : String) : Reader Operation := fun ts => do
  let t ← take [.word base,Optional.link,.lb] (← head ts)
  let (e,t) ← comma 8 t
  let (v,t) ← ValueChoice.Read.data (← take [.rb,.comma] t)
  let (msg,t) ← textToken (← take [.comma] t)
  pure (.test ⟨base,[.next true (.index e)],v,some msg⟩,← take [.rp,.semi] t)

def property (x : String) : Reader Nat := fun ts => do
  numberToken (← take [.comma,.word x,.colon] ts)

def namedObject : Reader Named := fun ts => do
  let (s,t) ← objectHead ts
  let (a,t) ← property "undefined" t
  let (b,t) ← property "$" t
  let (c,t) ← property "NaN" t
  let (d,t) ← property "null" t
  let (e,t) ← property "x" t
  let (f,t) ← property "true" t
  pure (⟨s,a,b,c,d,e,f⟩,← take [.rc,.semi] t)

def computed : Reader Program := fun ts => do
  let t ← take [.str (ascii "x"),.semi] (← beginConst "$" ts)
  let ((a,b),t) ← arrayDecl t
  let (truth,t) ← textToken (← take [.word "arr",.dot,.word "true",.eq] t)
  let ((w,d),t) ← decimal (← take [.semi,.word "arr",.lb] t)
  let (s,t) ← textToken (← take [.rb,.eq] t)
  let (o,t) ← namedObject (← take [.semi] t)
  let (r,t) ← three (keyed "arr") t
  let (s₁,t) ← three (keyed "arr") t
  let (m,t) ← keyed "arr" t
  let (u,t) ← three (keyed "obj") t
  let (v,t) ← three (keyed "obj") t
  pure (⟨.computed a b truth w d s o,r ++ s₁ ++ [m] ++ u ++ v⟩,t)

end Read

end JsProof.Test262.ChainKey
