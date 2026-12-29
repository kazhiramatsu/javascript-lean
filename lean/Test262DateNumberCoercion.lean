import Test262DateCalendarReads
import ObjectDateHint
import ObjectStringConversion

/-! Number-preference conversion of a Date instance in the display
realm. The inherited hook dispatches to valueOf. All subsequent
ordinary calls and allocations preserve the original hook. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.DateNumberCoercion
open Objects Objects.Dates DateDisplayRealm
open DateHintRealm (symbol)
open GeneratorMeta (V)
open Conversion (Operations)
open Conversion.Exotic (argument)

abbrev W := Dates.World Unit

structure Active (w : W) : Prop where
  dates : Ready w
  method : IntrinsicOwn.HasSlot w.heap 1 (.symbol symbol) (.data (.object 9) false false true)

theorem active : Active initial := ⟨ready,⟨proto,rfl,rfl⟩⟩

theorem Active.keep (pre : Active w) (ext : w.extendsHeap t) : Active t :=
  ⟨pre.dates.keep ext,DateRealm.keeps ext pre.method⟩

def get : Calls Unit := fun _ _ _ h => (.typeError,h)

def ordinary (w : W) : Operations Unit where
  get h i k := Objects.get get h i k (.object i) 2
  callable _ v := decide (v = .object 18)
  call h v self args :=
    match v,self,args with
    | .object 18,.object i,[] => do
      let (r,t) ← DateValueSlot.invoke {w with heap := h} i
      return (.normal r,t.heap)
    | _,_,_ => none

def exotic (w : W) : Operations Unit where
  get := (ordinary w).get
  callable _ v := decide (v = .object 9)
  call h v self args :=
    match v,args with
    | .object 9,[hint] => ToPrimitive.run (ordinary w) h self hint
    | _,_ => none

def ops (w : W) : Strings.Ops Unit :=
  ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,exotic w,symbol,fun _ _ => none⟩

def hint := argument (some .number)
def result (e : Epoch) : V := .primitive (.number (Canonical.number e))

structure Converted (w : W) (i : ObjectId) (e : Epoch) : Prop where
  value : DateValueSlot.ValueRead realm 18 w i e
  ordinaryCall : ToPrimitive.Steps (ordinary w) w.heap hint (.object i) (.normal (result e),w.heap)
  operator : Conversion.Exotic.FromObject (exotic w) symbol w.heap i (some .number)
    (.normal (result e),w.heap)
  number : Strings.Coerced (ops w) w.heap (.object i) .number (ops w).codec.asNumber
    (.normal (Canonical.number e),w.heap)

theorem converted (pre : Active w) (obj : DateRealm.Holds realm w i e) : Converted w i e := by
  have value := pre.dates.valueRead obj
  have returned : (ordinary w).call w.heap (.object 18) (.object i) [] =
      some (.normal (result e),w.heap) := by
    change (do
      let (v,t) ← DateValueSlot.invoke w i
      pure (Objects.Completion.normal v,t.heap)) = _
    rw [value.result]
    cases e <;> rfl
  have tried : Conversion.Attempts (ordinary w) w.heap i Conversion.valueOfKey
      (.normal (some (result e)),w.heap) :=
    .called (get_iff.mp (value.lookup get)) rfl returned
  have hook : ToPrimitive.Steps (ordinary w) w.heap hint (.object i)
      (.normal (result e),w.heap) :=
    .methods (p := .number) rfl (.immediate tried)
  obtain ⟨_,node,field⟩ := pre.method
  have loaded : Get get w.heap i (.symbol symbol) (.object i) 2 (.normal (.object 9),w.heap) :=
    ⟨_,Search.parent obj.node rfl rfl (.own node field),Objects.Read.data⟩
  have used : Conversion.Exotic.FromObject (exotic w) symbol w.heap i (some .number)
      (.normal (result e),w.heap) :=
    .called (out := (.normal (result e),w.heap)) (get_iff.mp loaded) rfl rfl (ToPrimitive.run_iff.mpr hook)
  exact ⟨value,hook,used,.value (x := result e) used rfl⟩

end JsProof.Test262.DateNumberCoercion
