import Test262Uint8FactoryProgram

/-!
Both static calls, the explicit throwing constructor, and the two prototype assertions are consumed in full. An additional subclass method or any spelling of the call target outside the profile is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Factory
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method key)

open JsProof.Test262.Runtime (Tokens)
open Uint8Store.Read (Parts take text same)
open Uint8Guard.Read (consume raise)
namespace Read

def check (obj : String) : Parts :=
  same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word obj,.rp,.comma,
    .word "Uint8Array",.dot,.word "prototype",.rp,.semi]

def declaration : Parts :=
  [.word "class",.word "Subclass",.word "extends",.word "Uint8Array",.lc,
    .word "constructor",.lp,.rp,.lc] ++
  raise "subclass constructor called" ++ [.rc,.rc]

def fit (m : Format) (ts : Tokens) : Option Program := do
  let name := m.method.key
  let (s,t) ← text (← take (Uint8Store.Read.bind name ++
    [.word "Uint8Array",.dot,.word name,.semi] ++ Uint8Store.Read.bind "noReceiver" ++
    [.word name,.lp]) ts)
  let (u,t) ← text (← consume false ([.rp,.semi] ++ check "noReceiver" ++ declaration ++
    Uint8Store.Read.bind "fromSubclass" ++ [.word "Subclass",.dot,.word name,.lp]) t)
  let [] ← take ([.rp,.semi] ++ check "fromSubclass") t | none
  return ⟨m,s,u⟩

end Read

def lex := Uint8Guard.lex
def parse (ts : Tokens) := Read.fit .base64 ts <|> Read.fit .hex ts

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


theorem Pass.results (ok : Pass strict source) :
    ∃ ts p xs ys, LexedWith lex strict source ts ∧ parse ts = some p ∧
      Finished p xs ys ∧ Viewed (.full xs) ∧ Viewed (.full ys) := by
  obtain ⟨ts,p,read,parsed,xs,ys,done⟩ := ok
  exact ⟨ts,p,xs,ys,read,parsed,done,done.first.bytes,done.second.bytes⟩

end JsProof.Test262.Uint8Factory
