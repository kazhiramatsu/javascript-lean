import Test262BufferProtectRun

/-!
Use literals as hints, then consume the entire program, including receiver names, argument order, labels and all assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferProtect
open JsProof.Test262.Runtime (Lexeme Tokens)

abbrev lex := BufferBrand.lex

namespace Read
open BufferBrand.Read (txt Parts throws reset declared loop)

def declare (x : String) (expr : Parts) : Parts :=
  [.word "var",.word x,.eq] ++ expr ++ [.semi]

def alloc (n : Nat) : Parts :=
  [.word "new",.word "ArrayBuffer",.lp,.number n,.rp]

def freeze (input : Parts) : Parts :=
  input ++ [.dot,.word "transferToImmutable",.lp,.rp]

def locked (n : Nat) : Parts := freeze ([.lp] ++ alloc n ++ [.rp])

def detach (x : String) : Parts := [.word "$DETACHBUFFER",.lp,.word x,.rp,.semi]

def read (x : String) (v : Bool) : Parts :=
  [.word "assert",.dot,.word "sameValue",.lp,.word x,.dot,.word "immutable",.comma,
    .word (if v then "true" else "false"),.rp,.semi]

def compare (called : Bool) (text : Parts) : Parts :=
  [.word "assert",.dot,.word "compareArray",.lp,.word "calls",.comma,.lb] ++
  (if called then [txt "newLength.valueOf"] else []) ++ [.rb,.comma] ++ text ++ [.rp,.semi]

def denied (a : Action) (called : Bool) (n k : Nat) : Parts :=
  let call : Parts := [.word "ab",.dot,.word a.name,.lp]
  let msg := if a = .resize then "Must verify internal slots before reading newLength."
    else "Must read newLength before verifying mutability."
  [.word "var"] ++ reset ++ declare "ab" (locked n) ++
  throws (call ++ (if a = .resize then [.number 0] else []) ++ [.rp]) [] ++
  throws (call ++ BufferBrand.Read.hook "newLength" k ++ [.rp]) [] ++
  compare called [txt msg]

def during (k : Nat) : Parts :=
  [.word "becomesDetached",.dot,.word "transferToImmutable",.lp,.lc,.word "valueOf",
    .lp,.rp,.lc,.word "calls",.dot,.word "push",.lp,txt "newLength.valueOf",.rp,.semi] ++
  detach "becomesDetached" ++ [.word "return",.number k,.semi,.rc,.rc,.rp]

def reentry (n k : Nat) : Parts :=
  let msg := "] Must read arguments before verifying detachability."
  [.word "var"] ++ reset ++ declared "newLength" k ++ declare "detached" (alloc n) ++
  detach "detached" ++ declare "immutable" (locked n) ++
  declare "badReceivers" [.lb,.lb,txt "detached ArrayBuffer",.comma,.word "detached",.rb,
    .comma,.lb,txt "immutable ArrayBuffer",.comma,.word "immutable",.rb,.rb] ++
  loop .objects .transfer ++ reset ++
  throws [.word "value",.dot,.word "transferToImmutable",.lp,.word "newLength",.rp]
    [.comma,.word "label"] ++
  compare true [txt "[",.plus,.word "label",.plus,txt msg] ++ [.rc] ++ reset ++
  declare "becomesDetached" (alloc n) ++
  throws (during k) [.comma,txt "becomes detached"] ++
  compare true [txt ("[becomes detached" ++ msg)]

def terms (p : Program) : Parts :=
  match p.task with
  | .query x y z =>
    declare "ab" (alloc p.size) ++ read "ab" x ++ declare "iab" (freeze [.word "ab"]) ++
    read "iab" y ++ detach "ab" ++ read "ab" z
  | .denied a called => denied a called p.size p.arg
  | .reentry => reentry p.size p.arg

def numbers : Tokens → List Nat
  | [] => []
  | ⟨.number n,_⟩ :: ts => n :: numbers ts
  | _ :: ts => numbers ts

def flags : Tokens → List Bool
  | [] => []
  | ⟨.word "true",_⟩ :: ts => true :: flags ts
  | ⟨.word "false",_⟩ :: ts => false :: flags ts
  | _ :: ts => flags ts

def action : Tokens → Option Action
  | [] => none
  | ⟨.word "resize",_⟩ :: _ => some .resize
  | ⟨.word "transfer",_⟩ :: _ => some .preserve
  | ⟨.word "transferToFixedLength",_⟩ :: _ => some .fixed
  | _ :: ts => action ts

def logged : Tokens → Bool
  | [] => false
  | ⟨.lb,_⟩ :: ⟨.str _,_⟩ :: _ => true
  | _ :: ts => logged ts

def hint (ts : Tokens) : Option Program :=
  match numbers ts, flags ts with
  | [n], [x,y,z] => some ⟨.query x y z,n,0⟩
  | [n,k], [] | [n,0,k], [] => do
    return ⟨.denied (← action ts) (logged ts),n,k⟩
  | k :: n :: _ :: _ :: _, [] => some ⟨.reentry,n,k⟩
  | _,_ => none

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.hint ts
  let [] ← BufferBrand.Read.take false (Read.terms p) ts | none
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    ts.map Runtime.Token.lexeme = Read.terms p := by
  rw [parse] at ok
  obtain ⟨a,_,b⟩ := GeneratorMeta.unpack ok
  obtain ⟨t,consumed,done⟩ := GeneratorMeta.unpack b
  cases t with
  | cons => cases done
  | nil =>
    have eq : some a = some p := done
    cases eq
    have closed := BufferBrand.Read.consumed consumed
    rw [List.map_nil,List.append_nil] at closed
    exact closed

end JsProof.Test262.BufferProtect
