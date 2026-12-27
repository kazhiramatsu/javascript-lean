import Test262ArraySearchConversion

/-! All argument expressions are evaluated before the search, even those
beyond the second argument. Omission of fromIndex is retained independently
of the argument value. An unsupported operation cannot discharge an
assert.throws assertion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchScripts
open Objects Values ArraySearch

def budget := 256

def arguments (m : Method) (receiver : V) : List V → Request
  | [] => ⟨m,receiver,.undef,none⟩
  | x :: xs => ⟨m,receiver,x,xs.head?⟩

def Call.receiver (c : Call) (i : ObjectId) (h : Realm) : Option (V × Realm) :=
  match c.explicit with
  | none => some (.object i,h)
  | some expr => expr.eval h

def Call.request (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← c.holder.eval h | none
  guard (ArrayScripts.isArray ready i)
  let (receiver,t) ← c.receiver i ready
  let (vs,next) ← evalList Input.eval t c.args
  return (arguments c.method receiver vs,next)

def Call.eval (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request h).bind fun (r,t) => invoke ops t r budget

def Expr.eval (h : Realm) : Expr → Option (V × Realm)
  | .input v => v.eval h
  | .search c => do
    let (.normal v,t) ← c.eval h | none
    return (v,t)

def step (h : Realm) : Statement → Option Realm
  | .bind fresh name expr => do
    guard (fresh || (ArrayScripts.lookup h name).isSome)
    let (v,next) ← expr.eval h
    return ArrayScripts.declare next name v
  | .uninitialized name =>
    if (ArrayScripts.lookup h name).isSome then some h
    else some (ArrayScripts.declare h name .undef)
  | .write receiver property expr => do
    let (.object i,next) ← receiver.eval h | none
    let k ← property.eval next
    let (v,ready) ← expr.eval next
    write ready i k v
  | .same neg left right => do
    let (x,next) ← left.eval h
    let (y,after) ← right.eval next
    if ArrayScripts.same neg x y then some after else none
  | .throws c => do
    let (.typeError,t) ← c.eval h | none
    return t

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step h s).bind (fun next => execute next ss)

def asserts : Statement → Bool
  | .same .. | .throws .. => true
  | _ => false

def Expr.methodCall : Expr → Bool
  | .search _ => true
  | _ => false

def usesSearch : Statement → Bool
  | .bind _ _ e | .write _ _ e => e.methodCall
  | .uninitialized _ => false
  | .same _ a b => a.methodCall || b.methodCall
  | .throws _ => true

def check (ss : List Statement) : Bool :=
  ss.any usesSearch && ss.any asserts && (execute initial ss).isSome

end JsProof.Test262.SearchScripts
