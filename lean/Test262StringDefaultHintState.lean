import Test262StringDefaultHintSyntax

/-! Wrappers use the constructor and UTF-16 indexed exotic allocation.
An override is an ordinary Set on an existing box. Only method names
are writable, so neither length nor any indexed property is a target. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open Objects.Strings

def input : Option Text → Creation.Input
  | none => .missing
  | some s => .supplied (.primitive (.text s)) none

def bind (x : String) (v : Objects.Value) (h : World) :=
  {h with extra.locals := ⟨x,v,false⟩ :: h.extra.locals}

def lookup (h : World) (x : String) :=
  (h.extra.locals.find? fun b => decide (b.name = x)).map StringScripts.Binding.value

theorem latest (x : String) (v : Objects.Value) (h : World) :
    lookup (bind x v h) x = some v := by
  unfold lookup bind
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_true (Eq.refl x)]
  rfl

def construct (h : World) (x : String) (s : Option Text) : Option World := do
  let (.normal (.object i),t) ← Creation.run StringCreation.realm h true (input s) | none
  return bind x (.object i) t

def Constructed (h : World) (x : String) (s : Option Text) (u : World) :=
  ∃ i t, Creation.Executed StringCreation.realm h true (input s) (.normal (.object i),t) ∧
    u = bind x (.object i) t ∧ lookup u x = some (.object i)

theorem constructed (ok : construct h x s = some u) : Constructed h x s u := by
  obtain ⟨⟨c,t⟩,yes,done⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal v =>
    cases v with
    | object i => cases done; exact ⟨i,t,Creation.executed yes,rfl,latest ..⟩
    | _ => cases done
  | _ => cases done

def literal (fields : Fields) : StringScripts.Argument :=
  .object (fields.map fun (name,n) => (.string name,.datum (.number (Number.ofNat n))))

def record (h : World) (x : String) (fields : Fields) : Option World := do
  let (v,t) ← StringScripts.evaluate (literal fields) h
  return bind x v t

def Recorded (h : World) (x : String) (fields : Fields) (u : World) :=
  ∃ v t, StringScripts.evaluate (literal fields) h = some (v,t) ∧
    u = bind x v t ∧ lookup u x = some v

theorem recorded (ok : record h x fs = some u) : Recorded h x fs u := by
  obtain ⟨⟨v,t⟩,yes,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨v,t,yes,rfl,latest ..⟩

def constant (s : Text) : StringScripts.Body := ⟨none,.give (.atom (.datum (.text s)))⟩

def box (h : World) (x : String) : Option ObjectId := do
  let .object i ← lookup h x | none
  let some (_,Objects.Value.primitive (.text _)) :=
    h.extra.wrappers.find? (fun p => p.1 == i) | none
  return i

def closure (h : World) (s : Text) : ObjectId × World :=
  let (j,t) := h.allocate (proto 34)
  (j,{t with extra.bodies := (j,constant s) :: t.extra.bodies})

theorem invokes (ok : closure h s = (j,t)) :
    StringScripts.user t j = some (constant s) ∧
    StringScripts.invoke (constant s) t = some (.normal (.primitive (.text s)),t) := by
  cases ok
  refine ⟨?_,rfl⟩
  unfold StringScripts.user
  dsimp only [closure,Heap.allocate]
  rw [List.find?_cons]
  dsimp only
  rw [show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]
  rfl

def install (h : World) (x : String) (m : Hook) (s : Text) : Option World := do
  let i ← box h x
  let (j,t) := closure h s
  let (.normal true,u) ← Objects.set getter t i m.field (.object j) (.object i) 3 | none
  return u

def Installed (h : World) (x : String) (m : Hook) (s : Text) (u : World) :=
  ∃ i j t, box h x = some i ∧ closure h s = (j,t) ∧
    Set getter t i m.field (.object j) (.object i) 3 (.normal true,u)

theorem installed (ok : install h x m s = some u) : Installed h x m s u := by
  obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
  cases create : closure h s with
  | mk j t =>
    rw [create] at rest
    obtain ⟨⟨c,y⟩,yes,done⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal b =>
      cases b with
      | true => cases done; exact ⟨i,j,t,ref,create,set_iff.mpr yes⟩
      | false => cases done
    | _ => cases done

end JsProof.Test262.StringDefaultHint
