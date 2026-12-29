import Test262ModuleObjectClasses
import Test262ModuleDeferredSyntax
import Test262ModuleCoordinationSyntax

/-!
Complete strict Module bodies. The class expression and the anonymous
default declaration have distinct evaluation rules. The private symbol
must be declared by the outer class, and neither method can shadow self.
A namespace reference must resolve back to this exact source file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.ModuleObject
open Objects
open GeneratorMeta (ascii key)

open Values
open Modules (File)

inductive Term where
  | prevent (target : String)
  | exported (observed : Text)
  | capture (label : String) (initial expected : Nat)
  deriving Repr, DecidableEq

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take sameLine)
open ModuleSourceRealm.Read (ending same)
open ModuleCoordination.Read (specifier)

def proxy (ts : Tokens) : Option Term := do
  let (target,t) ← specifier (← take [.word "import",.star,.word "as",.word "ns",.word "from"] ts)
  let t ← take [.semi,.word "var",.word "nsTarget",.eq,.word "new",.word "Proxy",.lp,.word "ns",
    .comma,.lc,.rc,.rp,.semi] t
  let t ← take [.word "var",.word "nsProxy",.eq,.word "new",.word "Proxy",.lp,.word "nsTarget",
    .comma,.lc,.word "preventExtensions",.colon,.word "undefined",.comma,.rc,.rp,.semi] t
  let [] ← ending (← take [.word "assert",.lp,.word "Reflect",.dot,.word "preventExtensions",
    .lp,.word "nsProxy",.rp] t) | none
  return .prevent target

def defaultField (ts : Tokens) : Option Term := do
  let t ← take [.word "var",.word "className",.semi,.word "export",.word "default",.word "class",.lc,
    .word "static",.word "f",.eq,.lp,.word "className",.eq,.word "this",.dot,.word "name",.rp,
    .semi,.rc] ts
  let ⟨.str text,_⟩::t ← take (same ++ [.word "className",.comma]) t | none
  let [] ← ending t | none
  return .exported text

def returned (ts : Tokens) : Option Tokens := do
  let u ← take [.word "return"] ts
  guard (sameLine u)
  return u

def nested (ts : Tokens) : Option Term := do
  let ⟨.word label,_⟩ :: ⟨.eq,_⟩ :: ⟨.number n,_⟩ :: t ←
    take [.word "class",.word "outer",.lc] ts | none
  guard ((bytes label).head? == some '#' && label != "#constructor")
  let t ← take [.semi,.word "f",.lp,.rp,.lc,.word "var",.word "self",.eq,.word "this",.semi] t
  let t ← take [.word "class",.word "inner",.lc,.word "g",.lp,.rp,.lc] (← returned t)
  let t ← take [.word "self",.dot,.word label,.semi,.rc,.rc,.rc,.rc] (← returned t)
  let t ← take [.word "var",.word "innerclass",.eq,.word "new",.word "outer",.lp,.rp,
    .dot,.word "f",.lp,.rp,.semi] t
  let t ← take [.word "var",.word "test",.eq,.word "new",.word "innerclass",.lp,.rp,
    .dot,.word "g",.lp,.rp,.semi] t
  let ⟨.number expected,_⟩ :: t ← take (same ++ [.word "test",.comma]) t | none
  let [] ← ending t | none
  return .capture label n expected

def body (ts : Tokens) := proxy ts <|> defaultField ts <|> nested ts

def parse (f : File) := do
  let cs := bytes f.source
  body (← ModuleDeferred.Lex.scan (cs.length+1) true cs)

def Parsed (f : File) (a : Term) :=
  ∃ ts, ModuleDeferred.Lex.Scanned true (bytes f.source) ts ∧ body ts = some a

theorem parsed {f a} (ok : parse f = some a) : Parsed f a := by
  obtain ⟨ts,h,r⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨_,ModuleDeferred.Lex.scanned h,r⟩

end Read
end JsProof.Test262.ModuleObject
