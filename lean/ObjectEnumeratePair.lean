import ObjectEnumerateOrdinary

/-!
For two ordinary enumerable own data properties, Object.entries reads
the second property on the heap that already contains the first pair.
The result entries and final list are three distinct allocations.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate
open Values
variable {S : Type} {h u t z : Heap S} {i a b j : ObjectId}
  {o : Object} {x y : Text} {v w : Value} {f : Arrays.Factory S}

def item (name : Text) (value : Value) : List Value := [.primitive (.text name),value]

def entryEvents (i j : ObjectId) (s : Text) (x : Value) : List Event :=
  [.effect (.own i (.string s) (.normal (some (.fresh x)))),
   .effect (.read i (.string s) (.normal x)),.array (item s x) j]

def twoEvents (i a b j : ObjectId) (x y : Text) (v w : Value) :=
  [.effect (.keys i (.normal [.string x,.string y]))] ++
    entryEvents i a x v ++ entryEvents i b y w ++ [.array [.object a,.object b] j]

theorem fresh_data (call : Calls S) {k : Key}
    (node : h.node i = some o) (hit : o.own k = some (.fresh v)) :
    Get call h i k (.object i) h.nodes.length (.normal v,h) := by
  cases len : h.nodes.length with
  | zero =>
    have lt := Heap.node_lt node
    rw [len] at lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ => exact ⟨_,.own node hit,.data⟩

theorem entry (call : Calls S) (node : h.node i = some o)
    (hit : o.own (.string x) = some (.fresh v))
    (made : create f h (item x v) = some (a,u)) (rest : List Key) (rev : List Value) :
    runPhase (ordinary f call Assign.noBox) h (walk .entries i (.string x :: rest) rev) =
      (runPhase (ordinary f call Assign.noBox) u (walk .entries i rest (.object a::rev))).map
        (Trace.prepend (entryEvents i a x v)) := by
  have own := Assign.ordinary_own node call Assign.noBox (.string x)
  rw [hit] at own
  exact entry_visible (ops := ordinary f call Assign.noBox) own rfl
    (get_iff.mp (fresh_data call node hit)) made rest rev

theorem two_entries (call : Calls S) (node : h.node i = some o)
    (names : o.ownKeys = [.string x,.string y])
    (left : o.own (.string x) = some (.fresh v)) (right : o.own (.string y) = some (.fresh w))
    (first : create f h (item x v) = some (a,u))
    (second : create f u (item y w) = some (b,t))
    (both : create f t [.object a,.object b] = some (j,z)) :
    Enumerates (ordinary f call Assign.noBox) h (.enumerable .entries) (.object i)
      ⟨.normal j,z,twoEvents i a b j x y v w⟩ := by
  apply run_iff.mp
  rw [snapshot (ops := ordinary f call Assign.noBox) (Assign.ordinary_keys node call Assign.noBox),
    names,fromKeys,entry call node left first,entry call ((created first).preserves node) right second,
    walk]
  dsimp only
  rw [show [Value.object b,.object a].reverse = [.object a,.object b] by rfl,runPhase]
  change create (ordinary f call Assign.noBox).factory t [.object a,.object b] = _ at both
  rw [both]
  rfl

end JsProof.Objects.Enumerate
