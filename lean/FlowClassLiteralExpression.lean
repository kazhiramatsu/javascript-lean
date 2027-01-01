import FlowClassLiteralBuild

/-! Expressions distinguish inherited lookup from own descriptor
    retrieval. A method call begins on the getter's post-state and
    uses the original receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def read (i : ObjectId) (k : Text) : Code V :=
  .read fun h =>
  insist (readable h i k) <|
  (Flow.OrdinaryAccess.get fire i (.string k) (.object i) h.nodes.length).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt getter"

theorem accessed (i k h) : effect (read i k) h = readAt h i k := by
  rw [read,effect,readAt]
  cases readable h i k with
  | false => rfl
  | true =>
    rw [show insist true = (id : Code V → Code V) from rfl]
    dsimp only [id]
    rw [sequence,effect_of_implements (Flow.OrdinaryAccess.get_iff dispatch ..)]
    cases Objects.get invoke h i (.string k) (.object i) h.nodes.length with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def invokeMethod (i : ObjectId) (v : V) (arg : Option Datum) : Code V :=
  match v with
  | .object f =>
    if f = toStringId then
      insist arg.isNone (.done (.primitive (.text (unitCodes "[object Object]"))))
    else
      (fire f (.object i) (arg.toList.map Objects.Value.primitive)).bind fun
      | .normal out => .done out
      | _ => .blocked "abrupt method"
  | _ => .blocked "not a function"

theorem invoked (i v arg h) : effect (invokeMethod i v arg) h = call h i v arg := by
  cases v with
  | object f =>
    dsimp only [invokeMethod,call]
    by_cases eq : f = toStringId
    · rw [ite_eq_left eq,ite_eq_left eq]
      cases arg.isNone <;> rfl
    rw [ite_eq_right eq,ite_eq_right eq,sequence,fire_effect]
    rcases invoke f (.object i) (arg.toList.map Objects.Value.primitive) h with
      ⟨_|_|_,_⟩ <;> rfl
  | _ => rfl

def parent (x : String) : Code V :=
  (receiverOf x).bind fun i =>
  .read fun h => fetch (h.node i) fun o =>
  match o.prototype with
  | none => .done (.primitive .null)
  | some p => .done (.object p)

theorem parent_effect (x h) : Reads h (parent x) (prototypeOf h x) := by
  rw [parent,prototypeOf]
  apply Reads.bind (receiver_effect x h)
  intro i
  rw [Reads,effect]
  apply Reads.fetch
  intro o
  cases o.prototype <;> rfl

def expr : Expr → Code V
  | .ref r => ref none .undef r
  | .field x k => (receiverOf x).bind fun i => read i k
  | .call x k arg => (receiverOf x).bind fun i =>
    (read i k).bind fun v => invokeMethod i v arg
  | .snapshot x k => describe x k
  | .prototype x => parent x
  | .prototypeName x => (parent x).bind fun
    | .object p => .read fun h =>
      insist (h.extra.nameless.contains p) (.done (.primitive (.text [])))
    | _ => .blocked "missing prototype object"
  | .root => .done (.object root)
  | .toStringFunction => .done (.object toStringId)
  | .instance x => (parent x).bind fun p =>
    insist (decide (p = .object root)) (.done (.primitive (.flag true)))

theorem query {A B : Type} {h : Store} {op : Code A} {out : Option A}
    {k : A → Code B} {f : A → Option (B × Store)}
    (head : Reads h op out)
    (tail : ∀ a, effect (k a) h = f a) :
    effect (op.bind k) h = (out >>= f) := by
  unfold Reads at head
  rw [sequence,head]
  cases out with
  | none => rfl
  | some a => exact tail a

theorem expr_effect (e h) : effect (expr e) h = e.eval h := by
  cases e with
  | «ref» r => exact create_effect false (.ref r) h
  | field x k =>
    rw [expr,Expr.eval]
    exact query (receiver_effect x h) (fun i => accessed i k h)
  | call x k arg =>
    rw [expr,Expr.eval]
    apply query (receiver_effect x h)
    intro i
    rw [sequence,accessed]
    cases readAt h i k with
    | none => rfl
    | some pair => rcases pair with ⟨v,t⟩; exact invoked i v arg t
  | snapshot => exact described ..
  | prototype x =>
    have seen := parent_effect x h
    unfold Reads at seen
    rw [expr,seen,Expr.eval]
    cases prototypeOf h x <;> rfl
  | prototypeName x =>
    rw [expr,Expr.eval]
    apply query (parent_effect x h)
    intro v
    cases v with
    | object p =>
      dsimp only [effect]
      cases h.extra.nameless.contains p <;> rfl
    | _ => rfl
  | «instance» x =>
    rw [expr,Expr.eval]
    apply query (parent_effect x h)
    intro p
    by_cases eq : p = .object root
    · rw [decide_eq_true eq]; unfold guard; rw [ite_eq_left eq]; rfl
    rw [decide_eq_false eq]; unfold guard; rw [ite_eq_right eq]; rfl
  | _ => rfl

def term (a : Term) : Code V :=
  (expr a.expr).bind fun v =>
  if a.typeOf then .read fun h => .done (.primitive (.text (unitCodes (valueType h v))))
  else .done v

theorem term_effect (a h) : effect (term a) h = a.eval h := by
  rw [term,sequence,expr_effect,Term.eval]
  cases a.expr.eval h with
  | none => rfl
  | some pair => cases pair; cases a.typeOf <;> rfl

end JsProof.Test262.ObjectLiteral.LiteralFlow
