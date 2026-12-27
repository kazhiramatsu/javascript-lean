import Test262PrivateScopeSyntax

/-!
Parsing method bodies and both kinds of class element. In this subset,
public names exclude the inherited Object and Function prototype keys and
all constructor-intrinsic properties. The independent public key _v can
only be written by a setter, so the assignment cannot call another gate.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

def ordinary (s : String) : Bool :=
  identifier s && !Realm.names.contains s &&
    !["length","name","caller","bind","apply","call","prototype","_v"].contains s

def simple (ts : Tokens) : Option Tokens := do eat .rp (← eat .lp ts)

def sameLine (ts : Tokens) : Option Tokens := do
  let t::_ := ts | none
  guard (!t.line)
  return ts

def returning (ts : Tokens) : Option (Bool × Tokens) := do
  match eat (.word "return") ts with
  | none => return (false,ts)
  | some rest => return (true,← sameLine rest)

def params : Read (List String)
  | ⟨.rp,_⟩ :: ts => some ([],ts)
  | ⟨.word a,_⟩ :: ⟨.rp,_⟩ :: ts => do
    guard (Realm.available a)
    return ([a],ts)
  | ⟨.word a,_⟩ :: ⟨.comma,_⟩ :: ⟨.word b,_⟩ :: ⟨.rp,_⟩ :: ts => do
    guard (Realm.available a && Realm.available b && a != b)
    return ([a,b],ts)
  | _ => none

def formal (name : String) : List String → Option Nat
  | a :: b :: _ => if name == a then some 0 else if name == b then some 1 else none
  | [a] => if name == a then some 0 else none
  | [] => none

def rhs (ps : List String) (ts : Tokens) : Option (RHS × Tokens) := do
  if let ⟨.word v,_⟩ :: rest := ts then
    if let some index := formal v ps then return (.argument index,rest)
  let (d,rest) ← literal ts
  return (.value d,rest)

def effect (ps : List String) : Read Op
  | ⟨.assign,_⟩ :: ts => do
    let (v,rest) ← rhs ps ts
    return (.write v,rest)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.call,ts)
  | ts => some (.read,ts)

def access (ps : List String) (self : String) (mode : Capture) (ts : Tokens) :
    Option (Access × Tokens) := do
  let (ret,ts) ← returning ts
  let (root,ts) ← word ts
  let target ← if root == self then some Target.self else (formal root ps).map Target.argument
  let ⟨.hidden label,_⟩ :: ts ← eat .dot ts | none
  let (op,rest) ← effect ps ts
  return (⟨target,label,op,mode,ret⟩,← eat .rc (← terminate rest))

def arrow (ts : Tokens) : Option Tokens := do
  eat .colon (← sameLine (← simple ts))

def captured (ts : Tokens) : Option (Access × Tokens) := do
  let (kind,ts) ← word ts
  guard (kind == "const" || kind == "let")
  let (a,ts) ← word ts
  guard (Realm.available a)
  let ts ← eat .assign ts
  let (callback,body,rest) ←
    if let some rest := eat (.word "this") ts then do
      let (f,rest) ← word (← eat (.word "function") (← terminate rest))
      guard (Realm.available f && f != a)
      let (body,rest) ← access [] a .binding (← eat .lc (← simple rest))
      pure (f,body,rest)
    else do
      let (body,rest) ← access [] "this" .arrow (← eat .lc (← arrow ts))
      pure (a,body,← terminate rest)
  let (ret,rest) ← returning rest
  let rest ← simple (← eat (.word callback) rest)
  return ({body with returns := ret && body.returns},← eat .rc (← terminate rest))

def gate (getter : Bool) (ts : Tokens) : Option (MemberCode × Tokens) := do
  let (ps,ts) ← params (← eat .lp ts)
  guard (!getter || ps.isEmpty)
  let ts ← eat .lc ts
  if let ⟨.word initial,_⟩::_ := ts then
    if initial == "const" || initial == "let" then
      guard ps.isEmpty
      let (a,rest) ← captured ts
      return (.gate a getter,rest)
  let (a,rest) ← access ps "this" .direct ts
  return (.gate a getter,rest)

def privateBody (ts : Tokens) : Option (Exit × Tokens) := do
  let ts ← eat .lc (← simple ts)
  if let some rest := eat (.word "throw") ts then
    let rest ← eat (.word "new") (← sameLine rest)
    let rest ← simple (← eat (.word "Test262Error") rest)
    return (.harness,← eat .rc (← terminate rest))
  let (v,rest) ← literal (← sameLine (← eat (.word "return") ts))
  return (.constant v,← eat .rc (← terminate rest))

def setter (ts : Tokens) : Option (Hidden × Tokens) := do
  let ([arg],ts) ← params (← eat .lp ts) | none
  let (ret,ts) ← returning (← eat .lc ts)
  let ts ← eat (.word "_v") (← eat .dot (← eat (.word "this") ts))
  let ts ← eat (.word arg) (← eat .assign ts)
  return (.setter ret,← eat .rc (← terminate ts))

def init (ts : Tokens) : Option (Hidden × Tokens) := do
  if let some rest := eat (.word "function") ts then
    let (.constant d,rest) ← privateBody rest | none
    return (.callable d,← terminate rest)
  if let some rest := arrow ts then
    let (d,rest) ← literal rest
    return (.callable d,← terminate rest)
  let (d,rest) ← literal ts
  return (.field d,← terminate rest)

def hidden (ts : Tokens) : Option (Hidden × Tokens) := do
  if let some rest := eat .assign ts then return ← init rest
  if (eat .lp ts).isSome then
    let (result,rest) ← privateBody ts
    return (.method result,rest)
  return (.field .undef,← terminate ts)

def member : Read (String × MemberCode)
  | ⟨.word "set",_⟩ :: ⟨.hidden name,_⟩ :: ts => do
    let (h,rest) ← setter ts
    return ((name,.hidden h),rest)
  | ⟨.word "get",_⟩ :: ⟨.hidden name,_⟩ :: ts => do
    let (result,rest) ← privateBody ts
    return ((name,.hidden (.getter result)),rest)
  | ⟨.hidden name,_⟩ :: ts => do
    let (h,rest) ← hidden ts
    return ((name,.hidden h),rest)
  | ⟨.word "get",_⟩ :: ⟨.word name,_⟩ :: ts => do
    let (g,rest) ← gate true ts
    return ((name,g),rest)
  | ⟨.word name,_⟩ :: ts => do
    let (g,rest) ← gate false ts
    return ((name,g),rest)
  | _ => none

def multiple (rev : List Entry) : Nat → Read (List Entry)
  | 0, _ => none
  | n+1, ⟨.semi,_⟩ :: rest => multiple rev n rest
  | n+1, ts => do
    if (eat .rc ts).isSome then return (rev.reverse,ts)
    let mark := eat (.word "static") ts
    let tail := mark.getD ts
    if let ⟨.word _,_⟩ :: ⟨.assign,_⟩ :: ⟨.word "class",_⟩ :: _ := tail then
      return (rev.reverse,ts)
    let ((name,code),rest) ← member tail
    let e : Entry := ⟨mark.isSome,name,code⟩
    guard (if e.hidden then name != "constructor" else ordinary name)
    multiple (e::rev) n rest

def children (rev : List Child) : Nat → Read (List Child)
  | 0, _ => none
  | _, ⟨.rc,_⟩ :: rest => some (rev.reverse,rest)
  | n+1, ⟨.semi,_⟩ :: rest => children rev n rest
  | n+1, ts => do
    let mark := eat (.word "static") ts
    let (name,ts) ← word (mark.getD ts)
    guard (ordinary name)
    let ts ← eat .lc (← eat (.word "class") (← eat .assign ts))
    let (entries,rest) ← multiple [] (ts.length+1) ts
    children (⟨mark.isSome,name,entries⟩::rev) n (← terminate (← eat .rc rest))

def subject (ts : Tokens) : Option (Class × Tokens) := do
  let (name,expression,ts) ←
    if let some tail := eat (.word "var") ts then do
      let (name,rest) ← word tail
      pure (name,true,← eat (.word "class") (← eat .assign rest))
    else do
      let (name,rest) ← word (← eat (.word "class") ts)
      pure (name,false,rest)
  guard (className name)
  let (entries,ts) ← multiple [] (ts.length+1) (← eat .lc ts)
  let (nested,rest) ← children [] (ts.length+1) ts
  let main : Class := ⟨name,entries,nested⟩
  guard main.valid
  return (main,← if expression then terminate rest else some rest)
end JsProof.Test262.Classes.PrivateScope
