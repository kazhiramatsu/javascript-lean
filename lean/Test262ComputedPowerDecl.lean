import Test262ComputedPowerLex

/-!
Full computed declarations. The two arms cover an object literal and an instance/static class pair, including paired get/set accessors. Arrow fields and methods keep distinct descriptor owners.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedPower
open Values (Number Datum Text)
open Objects (Key Object Descriptor Found Heap Outcome)
open Classes.DecimalKeys (Fixed splitBind)
open Classes.DecimalKeys (Tag)

namespace Read

def body (ts : Tokens) : Option (Number × Tokens) := do
  let t ← take [.lc,.word "return"] ts
  let (n,t) ← literal true t
  pure (n,← take [.semi,.rc] t)

def arrowHead : Tokens → Option Tokens
  | .plain ⟨.lp,_⟩::.plain ⟨.rp,_⟩::.plain ⟨.arrow,false⟩::t => some t
  | _ => none

def ordinary (ts : Tokens) : Option (Member × Tokens) := do
  match ts with
  | .plain ⟨.assign,_⟩::t =>
    match arrowHead t with
    | some rest =>
      let (n,t) ← body rest
      pure (.arrow n,← take [.semi] t)
    | none =>
      let (n,t) ← literal false t
      pure (.field n,← take [.semi] t)
  | _ =>
    let t ← take [.lp,.rp] ts
    let (n,t) ← body t
    pure (.method n,t)

def getter : Tokens → Bool × Tokens
  | .plain ⟨.word "get",_⟩::t => (true,t)
  | t => (false,t)

def statics (st : Bool) (t : Tokens) : Option Tokens :=
  if st then take [.word "static"] t else some t

def member (st : Bool) (ts : Tokens) : Option (Expr × Member × Tokens) := do
  let t ← statics st ts
  let (pair,t) := getter t
  let t ← take [.lb] t
  let (e,t) ← expression t
  let t ← take [.rb] t
  if pair then
    let t ← take [.lp,.rp] t
    let (read,t) ← body t
    let t ← statics st t
    let t ← take [.word "set",.lb] t
    let t ← same e t
    let t ← take [.rb,.lp,.word "v",.rp] t
    let (write,t) ← body t
    pure (e,.pair read write,t)
  else
    let (m,t) ← ordinary t
    pure (e,m,t)

def asObject (ts : Tokens) : Option (Expr × Layout × Tokens) := do
  let t ← take [.word "let",.word "o",.assign,.lc,.lb] ts
  let (e,t) ← expression t
  let t ← take [.rb,.colon] t
  let (n,t) ← literal false t
  pure (e,⟨.field n,none⟩,← take [.rc,.semi] t)

def classHead : Tokens → Option Tokens
  | .plain ⟨.word "class",_⟩::t => take [.word "C",.lc] t
  | t => take [.word "let",.word "C",.assign,.word "class",.lc] t

def asClass (ts : Tokens) : Option (Expr × Layout × Tokens) := do
  let t ← classHead ts
  let (e,i,t) ← member false t
  let (other,c,t) ← member true t
  guard (e = other)
  let t ← take [.rc,.semi,.word "let",.word "c",.assign,.word "new",.word "C",.lp,.rp,.semi] t
  pure (e,⟨i,some c⟩,t)

def declaration (ts : Tokens) : Option (Expr × Layout × Tokens) :=
  match asObject ts with
  | some p => some p
  | none => asClass ts

end Read

end JsProof.Test262.ComputedPower
