import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
  All inside the point / Всё внутри точки
  Research question: Aleksey Salkutsan. Formalization: Lina (AI assistant).
  Target: Lean 4.31.0, mathlib fabf563a7c95a166b8d7b6efca11c8b4dc9d911f.
  These are model theorems, not claims about physical reality or consciousness.
-/
namespace Point
abbrev A := Fin 5
abbrev Word (n : ℕ) := Fin n → A
abbrev Stream := ℕ → A

/- I. Finite observations, compatibility and the inverse limit of sets. -/
def view (n : ℕ) (x : Stream) : Word n := fun i => x i.val
def forget {n : ℕ} (u : Word (n+1)) : Word n := fun i => u i.castSucc
def extend {n : ℕ} (w : Word n) (a : A) : Word (n+1) :=
  Fin.snoc (α := fun _ => A) w a

theorem word_count (n : ℕ) : Fintype.card (Word n) = 5^n := by
  simp [Word, A]

theorem forget_view (x : Stream) (n : ℕ) : forget (view (n+1) x) = view n x := rfl

theorem forget_extend {n} (w : Word n) (a : A) : forget (extend w a) = w :=
  Fin.init_snoc (α := fun _ => A) a w

def fibreEquiv {n} (w : Word n) : A ≃ {u : Word (n+1) // forget u = w} where
  toFun a := ⟨extend w a, forget_extend w a⟩
  invFun u := u.val (Fin.last n)
  left_inv a := Fin.snoc_last (α := fun _ => A) a w
  right_inv u := by
    apply Subtype.ext
    rcases u with ⟨u, hu⟩
    subst w
    exact Fin.snoc_init_self (α := fun _ => A) u

theorem five_extensions {n} (w : Word n) :
    Nat.card {u : Word (n+1) // forget u = w} = 5 := by
  rw [← Nat.card_congr (fibreEquiv w)]
  simp [A]

abbrev Limit := {u : (n : ℕ) → Word n // ∀ n, forget (u (n+1)) = u n}
def readBack (u : Limit) : Stream := fun i => u.val (i+1) (Fin.last i)

theorem coherent_read (u : Limit) (n : ℕ) : view n (readBack u) = u.val n := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rfl
    · exact (congrFun ih i).trans (congrFun (u.property n).symm i)

def inverseLimit : Stream ≃ Limit where
  toFun x := ⟨fun n => view n x, forget_view x⟩
  invFun := readBack
  left_inv _ := rfl
  right_inv u := Subtype.ext (funext (coherent_read u))

theorem all_views_determine (x y : Stream) :
    (∀ n, view n x = view n y) ↔ x = y := by
  constructor
  · intro h
    exact funext fun i => congrFun (h (i+1)) (Fin.last i)
  · rintro rfl n; rfl

theorem view_onto (n : ℕ) : Function.Surjective (view n) := by
  intro w
  refine ⟨fun i => if h : i < n then w ⟨i,h⟩ else 0, ?_⟩
  funext i; simp [view, i.isLt]

theorem hidden_pair (n : ℕ) (w : Word n) :
    ∃ x y : Stream, view n x = w ∧ view n y = w ∧ view (n+1) x ≠ view (n+1) y := by
  obtain ⟨x,hx⟩ := view_onto (n+1) (extend w 0)
  obtain ⟨y,hy⟩ := view_onto (n+1) (extend w 1)
  refine ⟨x,y,(congrArg forget hx).trans (forget_extend w 0),
    (congrArg forget hy).trans (forget_extend w 1), ?_⟩
  rw [hx,hy]
  intro e
  have h := congrFun e (Fin.last n)
  simp [extend, Fin.snoc_last] at h

theorem no_uniform_depth (n : ℕ) : ¬ Function.Injective (view n) := by
  obtain ⟨x,y,hx,hy,h⟩ := hidden_pair n (fun _ => 0)
  exact fun inj => h (congrArg _ (inj (hx.trans hy.symm)))

theorem finite_separation {x y : Stream} (h : x ≠ y) : ∃ n, view n x ≠ view n y := by
  by_contra! h'
  exact h ((all_views_determine x y).mp h')

/- II. Exact symbolic self-similarity. -/
open PiNat
theorem cylinder_clopen (x : Stream) (n : ℕ) : IsClopen (cylinder x n) := by
  refine ⟨?_, isOpen_cylinder (fun _ => A) x n⟩
  rw [cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

theorem cylinder_basis : TopologicalSpace.IsTopologicalBasis
    {s : Set Stream | ∃ (x : Stream) (n : ℕ), s = cylinder x n} :=
  isTopologicalBasis_cylinders (fun _ => A)

def push (a : A) (x : Stream) : Stream
  | 0 => a
  | i+1 => x i

theorem copy_iff (a : A) (z : Stream) : (∃ x, push a x = z) ↔ z 0 = a := by
  constructor
  · rintro ⟨x,rfl⟩; rfl
  · intro h
    refine ⟨fun i => z (i+1), ?_⟩
    funext i; cases i with
    | zero => exact h.symm
    | succ i => rfl

theorem push_injective (a : A) : Function.Injective (push a) :=
  fun _ _ e => funext fun i => congrFun e (i+1)

theorem first_shift (a : A) {x y : Stream} (h : x ≠ y) :
    firstDiff (push a x) (push a y) = firstDiff x y + 1 := by
  have hp := apply_firstDiff_ne (show push a x ≠ push a y from fun e => h (push_injective a e))
  apply Nat.le_antisymm
  · by_contra! hlt
    exact apply_firstDiff_ne h (show push a x (firstDiff x y + 1) =
      push a y (firstDiff x y + 1) from apply_eq_of_lt_firstDiff hlt)
  · generalize firstDiff (push a x) (push a y) = k at hp ⊢
    cases k with
    | zero => exact (hp rfl).elim
    | succ k =>
      by_contra! hlt
      exact hp (show x k = y k from apply_eq_of_lt_firstDiff (by omega))

noncomputable def gap (x y : Stream) : ℚ := by
  classical
  exact if x = y then 0 else (1/5 : ℚ) ^ firstDiff x y

theorem gap_zero (x y : Stream) : gap x y = 0 ↔ x = y := by
  classical
  by_cases h : x = y <;> simp [gap, h]

theorem gap_symm (x y : Stream) : gap x y = gap y x := by
  classical
  unfold gap; rw [firstDiff_comm x y, eq_comm (a := x) (b := y)]

theorem gap_nonneg (x y : Stream) : 0 ≤ gap x y := by
  unfold gap; split
  · exact le_rfl
  · exact pow_nonneg (by norm_num) _

theorem ultrametric (x y z : Stream) : gap x z ≤ max (gap x y) (gap y z) := by
  classical
  by_cases hx : x = z
  · rw [(gap_zero _ _).mpr hx]; exact le_max_of_le_left (gap_nonneg _ _)
  by_cases h : x = y
  · subst y; exact le_max_right _ _
  by_cases g : y = z
  · subst z; exact le_max_left _ _
  simp only [gap, if_neg hx, if_neg h, if_neg g]
  rcases le_total (firstDiff x y) (firstDiff y z) with hab | hba
  · apply le_max_of_le_left
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by simpa [min_eq_left hab] using min_firstDiff_le x y z hx)
  · apply le_max_of_le_right
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by simpa [min_eq_right hba] using min_firstDiff_le x y z hx)

theorem scale_one (a : A) (x y : Stream) : gap (push a x) (push a y) = gap x y / 5 := by
  classical
  by_cases h : x = y
  · subst y; simp [gap]
  have hp : push a x ≠ push a y := fun e => h (push_injective a e)
  simp only [gap, if_neg hp, if_neg h, first_shift a h, pow_succ]
  ring

def prepend (w : List A) (x : Stream) := w.foldr push x

theorem scale_prefix (w : List A) (x y : Stream) :
    gap (prepend w x) (prepend w y) = gap x y / 5 ^ w.length := by
  induction w with
  | nil => simp [prepend]
  | cons a w ih =>
    change gap (push a (prepend w x)) (push a (prepend w y)) = _
    rw [scale_one, ih, List.length_cons, pow_succ]
    ring

/- III. A response requires a distinction in the record it reads.
   We make no premise equating an attempt with a correct judgment. -/
theorem judgment_requires_distinction {Input Record Output : Type}
    (record : Input → Record) (answer : Record → Output) (x y : Input)
    (h : answer (record x) ≠ answer (record y)) : record x ≠ record y :=
  fun e => h (congrArg answer e)

theorem comparison_requires_distinction {X R : Type} (r : X → X → R) (judge : R → Bool)
    (correct : ∀ a b, judge (r a b) = true ↔ a = b) {x y : X} (h : x ≠ y) :
    r x x ≠ r x y := by
  intro he
  apply h
  apply (correct x y).mp
  rw [← he]
  exact (correct x x).mpr rfl

theorem no_conclusion_from_attempt_alone :
    ∃ (tries : Bool → Prop) (record : Bool → Bool),
      tries true ∧ tries false ∧ record true = record false :=
  ⟨fun _ => True, fun _ => false, trivial, trivial, rfl⟩

theorem invisible_neighbor (x : Stream) (n : ℕ) :
    ∃ y, view n x = view n y ∧ x ≠ y := by
  obtain ⟨a,b,ha,hb,h⟩ := hidden_pair n (view n x)
  by_cases e : x = a
  · exact ⟨b,hb.symm,fun eq => h (congrArg _ (e.symm.trans eq))⟩
  · exact ⟨a,ha.symm,e⟩

/-- Even an input-dependent finite observation bound at a positive instance fails. -/
theorem no_finite_equality_test (test : Stream → Stream → Bool)
    (correct : ∀ x y, test x y = true ↔ x = y) (x : Stream) (n : ℕ) :
    ∃ y, view n x = view n y ∧ test x x ≠ test x y := by
  obtain ⟨y,hy,h⟩ := invisible_neighbor x n
  exact ⟨y,hy,fun e => h ((correct x y).mp (e ▸ (correct x x).mpr rfl))⟩

/-- On a binary state space, a path to the other state must use the direct arc. -/
theorem binary_arc (R : Bool → Bool → Prop) {a b : Bool} (h : a ≠ b)
    (path : Relation.ReflTransGen R a b) : R a b := by
  induction path with
  | refl => exact (h rfl).elim
  | @tail c d _ e ih =>
    by_cases hc : a = c
    · exact hc.symm ▸ e
    · have eq : c = d := by cases a <;> cases c <;> cases d <;> simp_all
      exact eq ▸ ih hc

theorem binary_minimum (R : Bool → Bool → Prop) :
    (Relation.ReflTransGen R false true ∧ Relation.ReflTransGen R true false) ↔
    (R false true ∧ R true false) :=
  ⟨fun ⟨h,g⟩ => ⟨binary_arc R (by decide) h, binary_arc R (by decide) g⟩,
   fun ⟨h,g⟩ => ⟨.single h,.single g⟩⟩

/- IV. The unfilled wheel. An edge has a reference orientation only for algebra.
   An edge in a deeper graph is either a bridge between two top copies,
   or an edge inside a copy. Rows agree with the reader's bridges table. -/
abbrev B := Fin 8
def left : B → A := ![0,1,2,3,0,1,2,3]
def right : B → A := ![1,2,3,0,4,4,4,4]
def lp : B → A := ![1,2,3,0,2,3,0,1]
def rp : B → A := ![0,1,2,3,0,1,2,3]
def side (e : B) (b : Bool) := if b then right e else left e
def port (e : B) (b : Bool) := if b then rp e else lp e

theorem base_simple :
    (∀ i, left i ≠ right i) ∧
    (∀ i j, left i = left j → right i = right j → i = j) ∧
    (∀ i j, left i = right j → right i ≠ left j) := by decide

theorem spokes : ∀ a : A, a = 4 ∨ ∃ e, left e = a ∧ right e = 4 := by decide

def front {n : ℕ} (a : A) (w : Word n) : Word (n+1) :=
  Fin.cons (α := fun _ => A) a w
@[simp] theorem head_front {n} (a : A) (w : Word n) : front a w 0 = a := rfl
theorem front_eq {n} {a b : A} {w z : Word n} (h : front a w = front b z) :
    a = b ∧ w = z := by
  exact ⟨congrFun h 0, funext fun i => by simpa [front] using congrFun h i.succ⟩

def Edge : ℕ → Type
  | 0 => Empty
  | n+1 => B ⊕ (A × Edge n)

instance edgeFinite (n : ℕ) : Finite (Edge n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ n ih =>
    letI : Finite (Edge n) := ih
    exact inferInstanceAs (Finite (B ⊕ (A × Edge n)))

noncomputable instance edgeFT (n : ℕ) : Fintype (Edge n) := Fintype.ofFinite _

def tip : (n : ℕ) → Edge n → Bool → Word n
  | 0, e, _ => nomatch e
  | n+1, .inl e, b => front (side e b) (fun _ : Fin n => port e b)
  | n+1, .inr (a,e), b => front a (tip n e b)

theorem edge_count (n : ℕ) : Fintype.card (Edge n) = 2*(5^n-1) := by
  rw [← Nat.card_eq_fintype_card]
  induction n with
  | zero => simp [Edge]
  | succ n ih =>
    change Nat.card (B ⊕ (A × Edge n)) = _
    rw [Nat.card_sum,Nat.card_prod, ih, pow_succ]
    have h : 0 < 5^n := by positivity
    simp only [A, B, Nat.card_fin]
    omega

theorem no_loops (n) (e : Edge n) : tip n e false ≠ tip n e true := by
  induction n with
  | zero => exact isEmptyElim (α := Empty) e
  | succ n ih =>
    rcases (show B ⊕ (A × Edge n) from e) with i | ⟨a,i⟩
    · exact fun h => base_simple.1 i (front_eq h).1
    · exact fun h => ih i (front_eq h).2

theorem unique_edge (n) (e f : Edge n) (b : Bool)
    (h : tip n e false = tip n f b) (g : tip n e true = tip n f (!b)) :
    e = f ∧ b = false := by
  induction n with
  | zero => exact isEmptyElim (α := Empty) e
  | succ n ih =>
    change B ⊕ (A × Edge n) at e f
    rcases e with i | ⟨a,i⟩ <;> rcases f with j | ⟨d,j⟩
    · cases b with
      | false =>
        have eq := base_simple.2.1 i j (front_eq h).1 (front_eq g).1
        subst j; exact ⟨rfl,rfl⟩
      | true => exact (base_simple.2.2 i j (front_eq h).1 (front_eq g).1).elim
    · exact (base_simple.1 i ((front_eq h).1.trans (front_eq g).1.symm)).elim
    · cases b with
      | false => exact (base_simple.1 j ((front_eq h).1.symm.trans (front_eq g).1)).elim
      | true => exact (base_simple.1 j ((front_eq g).1.symm.trans (front_eq h).1)).elim
    · obtain ⟨rfl,rfl⟩ := ih i j (front_eq h).2 (front_eq g).2
      have eq := (front_eq h).1
      subst d; exact ⟨rfl,rfl⟩

/-- Every function constant across edges is constant everywhere. -/
theorem invariant_constant {T : Type} (n : ℕ) (f : Word n → T)
    (h : ∀ e, f (tip n e false) = f (tip n e true)) :
    ∀ x y, f x = f y := by
  induction n with
  | zero =>
    intro x y
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have inside (a : A) (u v : Word n) : f (front a u) = f (front a v) :=
      ih (fun z => f (front a z)) (fun e => h (.inr (a,e))) u v
    have hub (a : A) (w : Word n) : f (front a w) = f (front 4 (fun _ => 4)) := by
      rcases spokes a with ha | ⟨e,hl,hr⟩
      · subst a; exact inside _ _ _
      · have hb : f (front (left e) (fun _ => lp e)) =
            f (front (right e) (fun _ => rp e)) := h (.inl e)
        rw [hl,hr] at hb
        exact (inside a w _).trans (hb.trans (inside 4 _ _))
    have all (x : Word (n+1)) : f x = f (front 4 (fun _ => 4)) := by
      have eq : front (x 0) (fun i : Fin n => x i.succ) = x :=
        Fin.cons_self_tail (α := fun _ => A) x
      exact (congrArg f eq.symm).trans (hub _ _)
    exact fun x y => (all x).trans (all y).symm

def Adj (n : ℕ) (x y : Word n) : Prop :=
  ∃ e : Edge n, ∃ b : Bool, tip n e b = x ∧ tip n e (!b) = y

theorem connected (n : ℕ) (x y : Word n) : Relation.ReflTransGen (Adj n) x y := by
  let f := Relation.ReflTransGen (Adj n) x
  have inv (e : Edge n) : f (tip n e false) = f (tip n e true) := by
    exact propext ⟨fun p => p.tail ⟨e,false,rfl,rfl⟩,fun p => p.tail ⟨e,true,rfl,rfl⟩⟩
  exact Eq.mp (invariant_constant n f inv x y) .refl

/- V. Cycle rank: kernel of the transpose of the vertex-to-edge gradient over ℚ. -/
open Module
def grad (n : ℕ) : (Word n → ℚ) →ₗ[ℚ] (Edge n → ℚ) where
  toFun f e := f (tip n e true) - f (tip n e false)
  map_add' f g := by funext e; simp; ring
  map_smul' c f := by funext e; simp [mul_sub]

def constants (n : ℕ) : ℚ →ₗ[ℚ] (Word n → ℚ) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ker_grad (n : ℕ) : LinearMap.ker (grad n) = LinearMap.range (constants n) := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    have inv (e : Edge n) : f (tip n e false) = f (tip n e true) :=
      (sub_eq_zero.mp (show f (tip n e true) - f (tip n e false) = 0 from congrFun h e)).symm
    exact ⟨f (fun _ => 4),funext fun x => invariant_constant n f inv _ x⟩
  · rintro ⟨c,rfl⟩
    exact funext fun _ => sub_self c

theorem grad_nullity (n : ℕ) : finrank ℚ (LinearMap.ker (grad n)) = 1 := by
  have inj : Function.Injective (constants n) :=
    fun _ _ h => congrFun h (fun _ => 4)
  rw [ker_grad,LinearMap.finrank_range_of_inj inj,Module.finrank_self]

noncomputable def cycles (n : ℕ) := LinearMap.ker (grad n).dualMap

theorem cycle_rank (n : ℕ) : finrank ℚ (cycles n) = 5^n - 1 := by
  have a := (grad n).finrank_range_add_finrank_ker
  have b := (grad n).dualMap.finrank_range_add_finrank_ker
  rw [grad_nullity, Module.finrank_pi, word_count] at a
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq,
    Module.finrank_pi,edge_count] at b
  unfold cycles
  omega

theorem tenth_level :
    Fintype.card (Word 10) = 9765625 ∧ Fintype.card (Edge 10) = 19531248 ∧
    finrank ℚ (cycles 10) = 9765624 := by
  rw [cycle_rank, edge_count, word_count]
  decide

/- VI. A specific extension to infinite graphs. "Compatible" allows an edge
   to project to equality. Infinite adjacency also requires distinct endpoints. -/
theorem forget_front {n} (a : A) (w : Word (n+1)) :
    forget (front a w) = front a (forget w) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [forget, front]

theorem edge_projects (n : ℕ) (e : Edge (n+1)) :
    (forget (tip (n+1) e false) = forget (tip (n+1) e true)) ∨
    ∃ d : Edge n, ∀ b, forget (tip (n+1) e b) = tip n d b := by
  induction n with
  | zero => exact Or.inl (funext fun i => Fin.elim0 i)
  | succ n ih =>
    change B ⊕ (A × Edge (n+1)) at e
    rcases e with i | ⟨a,i⟩
    · exact Or.inr ⟨.inl i, fun b => forget_front _ _⟩
    · rcases ih i with h | ⟨d,h⟩
      · left; simp only [tip, forget_front, h]
      · right; exact ⟨.inr (a,d), fun b => by simp only [tip, forget_front, h]⟩

def Compatible (x y : Stream) : Prop :=
  ∀ n, view n x = view n y ∨ Adj n (view n x) (view n y)
def InfiniteAdj (x y : Stream) : Prop := x ≠ y ∧ Compatible x y

theorem view_push (n : ℕ) (a : A) (x : Stream) :
    view (n+1) (push a x) = front a (view n x) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [view, front, push]

theorem inside_iff {n} (a : A) (x y : Word n) :
    Adj (n+1) (front a x) (front a y) ↔ Adj n x y := by
  constructor
  · rintro ⟨e,b,h,g⟩
    change B ⊕ (A × Edge n) at e
    rcases e with i | ⟨d,i⟩
    · have eq := (front_eq h).1.trans (front_eq g).1.symm
      cases b with
      | false => exact (base_simple.1 i eq).elim
      | true => exact (base_simple.1 i eq.symm).elim
    · exact ⟨i,b,(front_eq h).2,(front_eq g).2⟩
  · rintro ⟨e,b,rfl,rfl⟩
    exact ⟨.inr (a,e),b,rfl,rfl⟩

theorem fractal_interface (a : A) (x y : Stream) :
    InfiniteAdj (push a x) (push a y) ↔ InfiniteAdj x y := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun e => h (congrArg (push a) e), fun n => ?_⟩
    have hh := g (n+1)
    rw [view_push,view_push,inside_iff] at hh
    exact hh.imp (fun e => (front_eq e).2) id
  · rintro ⟨h,g⟩
    refine ⟨fun e => h (push_injective a e),fun n => ?_⟩
    cases n with
    | zero => exact .inl (funext fun i => Fin.elim0 i)
    | succ n =>
      rw [view_push,view_push,inside_iff]
      exact (g n).imp (congrArg (front a)) id

theorem fractal_prefix (w : List A) (x y : Stream) :
    InfiniteAdj (prepend w x) (prepend w y) ↔ InfiniteAdj x y := by
  induction w with
  | nil => rfl
  | cons a w ih => exact (fractal_interface a _ _).trans ih

def ray (e : B) (b : Bool) : Stream := push (side e b) (fun _ => port e b)
theorem ray_edge (e : B) (b : Bool) : InfiniteAdj (ray e b) (ray e (!b)) := by
  constructor
  · intro h
    have he := congrFun h 0
    cases b with
    | false => exact base_simple.1 e he
    | true => exact base_simple.1 e he.symm
  · intro n
    cases n with
    | zero => exact .inl (funext fun i => Fin.elim0 i)
    | succ n =>
      right
      refine ⟨.inl e,b,?_,?_⟩ <;> simp only [ray, view_push, tip] <;> rfl

theorem lift_edge (n : ℕ) (e : Edge n) (b : Bool) :
    ∃ x y, InfiniteAdj x y ∧ view n x = tip n e b ∧ view n y = tip n e (!b) := by
  induction n with
  | zero => exact isEmptyElim (α := Empty) e
  | succ n ih =>
    change B ⊕ (A × Edge n) at e
    rcases e with i | ⟨a,i⟩
    · exact ⟨_,_,ray_edge i b,view_push n _ _,view_push n _ _⟩
    · obtain ⟨x,y,h,hx,hy⟩ := ih i
      exact ⟨_,_,(fractal_interface a x y).mpr h,
        (view_push n a x).trans (congrArg (front a) hx),
        (view_push n a y).trans (congrArg (front a) hy)⟩

theorem exact_projection (n : ℕ) (u v : Word n) (hne : u ≠ v) :
    Adj n u v ↔ ∃ x y, InfiniteAdj x y ∧ view n x = u ∧ view n y = v := by
  constructor
  · rintro ⟨e,b,rfl,rfl⟩
    exact lift_edge n e b
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact (h.2 n).resolve_left hne

theorem central_tip (n : ℕ) (e : Edge (n+1)) (b : Bool)
    (h : tip (n+1) e b (Fin.last n) = 4) :
    forget (tip (n+1) e b) = forget (tip (n+1) e (!b)) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    change B ⊕ (A × Edge (n+1)) at e
    rcases e with i | ⟨a,i⟩
    · have hp : ∀ j t, port j t ≠ 4 := by decide
      have hh : port i b = 4 := by
        change front (side i b) (fun _ : Fin (n+1) => port i b) (Fin.last n).succ = 4 at h
        simpa [front] using h
      exact (hp i b hh).elim
    · have hi : tip (n+1) i b (Fin.last n) = 4 := by
        change front a (tip (n+1) i b) (Fin.last n).succ = 4 at h
        simpa [front] using h
      simp only [tip, forget_front, ih i hi]

theorem central_isolated (y : Stream) : ¬ InfiniteAdj (fun _ => 4) y := by
  rintro ⟨h,c⟩
  apply h
  apply (all_views_determine _ _).mp
  intro n
  rcases c (n+1) with e | ⟨i,b,hx,hy⟩
  · exact congrArg forget e
  · have eq := central_tip n i b (by rw [hx]; rfl)
    rw [hx,hy] at eq
    exact eq

theorem limit_disconnected :
    ¬ Relation.ReflTransGen InfiniteAdj (fun _ => 4) (fun _ => 0) := by
  intro p
  have stop (y : Stream) (t : Relation.ReflTransGen InfiniteAdj (fun _ => 4) y) :
      y = (fun _ => 4) := by
    induction t with
    | refl => rfl
    | tail _ h ih => rw [ih] at h; exact (central_isolated _ h).elim
  exact (by decide : (0 : A) ≠ 4) (congrFun (stop _ p) 0)

theorem cylinder_frontier (x : Stream) (n : ℕ) : frontier (cylinder x n) = ∅ :=
  isClopen_iff_frontier_eq_empty.mp (cylinder_clopen x n)

/-- The central address is not exceptional: every finite observation hides
    a graph-isolated address and also a pair joined by an edge. -/
theorem frequent_center_isolated (x : Stream) (hc : ∀ n, ∃ m ≥ n, x m = 4) :
    ∀ y, ¬ InfiniteAdj x y := by
  rintro y ⟨h,c⟩
  apply h
  funext n
  obtain ⟨m,hm,h4⟩ := hc (n+1)
  have he : view m x = view m y := by
    rcases c (m+1) with e | ⟨i,b,hx,hy⟩
    · exact congrArg forget e
    · have eq := central_tip m i b (by rw [hx]; exact h4)
      rw [hx,hy] at eq
      exact eq
  exact congrFun he ⟨n,hm⟩

theorem isolated_in_every_view {n} (w : Word n) :
    ∃ x, view n x = w ∧ ∀ y, ¬ InfiniteAdj x y := by
  let x : Stream := fun i => if h : i < n then w ⟨i,h⟩ else 4
  refine ⟨x,?_,frequent_center_isolated x ?_⟩
  · funext i; simp [view, x, i.isLt]
  · intro j
    exact ⟨j+n,by omega,by simp [x]⟩

theorem edge_in_every_view (n) (w : Word n) :
    ∃ x y, view n x = w ∧ view n y = w ∧ InfiniteAdj x y := by
  induction n with
  | zero =>
    exact ⟨_,_,funext (fun i => Fin.elim0 i),funext (fun i => Fin.elim0 i),ray_edge 0 false⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy,h⟩ := ih (fun i => w i.succ)
    have hw : front (w 0) (fun i : Fin n => w i.succ) = w :=
      Fin.cons_self_tail (α := fun _ => A) w
    exact ⟨_,_,(view_push n (w 0) x).trans ((congrArg (front _) hx).trans hw),
      (view_push n (w 0) y).trans ((congrArg (front _) hy).trans hw),
      (fractal_interface (w 0) x y).mpr h⟩

/-- No function of that finite input alone can decide incidence correctly everywhere. -/
theorem no_local_incidence_test (n) (test : Word n → Prop) :
    ¬ ∀ x : Stream, test (view n x) ↔ ∃ y, InfiniteAdj x y := by
  intro good
  let w : Word n := fun _ => 4
  obtain ⟨u,hu,alone⟩ := isolated_in_every_view w
  obtain ⟨x,y,hx,_,e⟩ := edge_in_every_view n w
  have t := (good x).mpr ⟨y,e⟩
  rw [hx,← hu] at t
  obtain ⟨z,hz⟩ := (good u).mp t
  exact alone z hz

theorem clopen_with_crossing :
    ∃ x y, InfiniteAdj x y ∧ y ∉ cylinder x 1 ∧ frontier (cylinder x 1) = ∅ := by
  refine ⟨_,_,ray_edge 0 false,?_,cylinder_frontier _ _⟩
  intro h
  exact (by decide : (1 : A) ≠ 0) (mem_cylinder_iff.mp h 0 (by decide))

/- VII. Four oriented triangles in the first wheel, over ℚ. -/
def rim (i : B) : Edge 1 := .inl i
def faces : (Fin 4 → ℚ) →ₗ[ℚ] Module.Dual ℚ (Edge 1 → ℚ) where
  toFun c := {
    toFun := fun f =>
      c 0 * (f (rim 0) + f (rim 5) - f (rim 4)) +
      c 1 * (f (rim 1) + f (rim 6) - f (rim 5)) +
      c 2 * (f (rim 2) + f (rim 7) - f (rim 6)) +
      c 3 * (f (rim 3) + f (rim 4) - f (rim 7))
    map_add' := by intros; simp only [Pi.add_apply]; ring
    map_smul' := by intros; simp; ring }
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

def probe (i : B) (e : Edge 1) : ℚ := by
  change B ⊕ (A × Edge 0) at e
  exact Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0) e

theorem recover_faces (c : Fin 4 → ℚ) (i : Fin 4) :
    faces c (probe (Fin.castLE (by decide : 4 ≤ 8) i)) = c i := by
  fin_cases i <;> norm_num [faces,probe,rim, Fin.ext_iff] <;> rfl

theorem faces_injective : Function.Injective faces := by
  intro c d h
  funext i
  rw [← recover_faces c i, h, recover_faces]

theorem faces_are_cycles : LinearMap.range faces ≤ cycles 1 := by
  rintro _ ⟨c,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext; intro f
  let v (i : A) : Word 1 := fun _ => i
  have ends (i : B) (b : Bool) : tip 1 (rim i) b = v (side i b) := by
    funext j; fin_cases j; rfl
  have gd (i : B) : grad 1 f (rim i) = f (v (right i)) - f (v (left i)) := by
    change f (tip 1 (rim i) true) - f (tip 1 (rim i) false) = _
    rw [ends, ends]; rfl
  change faces c (grad 1 f) = 0
  simp only [faces, LinearMap.coe_mk, AddHom.coe_mk, gd]
  change c 0 * ((f (v 1) - f (v 0)) + (f (v 4) - f (v 1)) - (f (v 4) - f (v 0))) +
    c 1 * ((f (v 2) - f (v 1)) + (f (v 4) - f (v 2)) - (f (v 4) - f (v 1))) +
    c 2 * ((f (v 3) - f (v 2)) + (f (v 4) - f (v 3)) - (f (v 4) - f (v 2))) +
    c 3 * ((f (v 0) - f (v 3)) + (f (v 4) - f (v 0)) - (f (v 4) - f (v 3))) = 0
  ring

theorem filled_no_residual_cycles : LinearMap.range faces = cycles 1 := by
  apply Submodule.eq_of_le_of_finrank_eq faces_are_cycles
  rw [LinearMap.finrank_range_of_inj faces_injective,Module.finrank_pi,cycle_rank]
  decide

theorem outer_boundary (f : Edge 1 → ℚ) :
    faces (fun _ => 1) f = f (rim 0) + f (rim 1) + f (rim 2) + f (rim 3) := by
  simp [faces]; ring

theorem real_boundary : frontier (Set.Iio (0 : ℝ)) = {0} := frontier_Iio

/- VIII. When can an observer answer a binary question from a given record?
   Existence in classical logic is not a claim of computability. -/
theorem answer_iff {X R : Type} (record : X → R) (question : X → Prop) :
    (∃ answer : R → Prop, ∀ x, answer (record x) ↔ question x) ↔
    (∀ x y, record x = record y → (question x ↔ question y)) := by
  constructor
  · rintro ⟨answer,h⟩ x y e
    rw [← h x, ← h y,e]
  · intro h
    refine ⟨fun r => ∃ x, record x = r ∧ question x, fun x => ?_⟩
    exact ⟨fun ⟨y,e,q⟩ => (h y x e).mp q, fun q => ⟨x,rfl,q⟩⟩

theorem equality_iff_injective {X R : Type} (record : X → R) :
    (∃ answer : R → R → Prop, ∀ x y, answer (record x) (record y) ↔ x = y) ↔
    Function.Injective record := by
  constructor
  · rintro ⟨answer,h⟩ x y e
    apply (h x y).mp
    rw [e]
    exact (h y y).mpr rfl
  · intro h
    exact ⟨Eq, fun _ _ => ⟨fun e => h e, congrArg record⟩⟩

theorem mixed_witness (n) (w : Word n) :
    ∃ x y, view n x = w ∧ view n y = w ∧ (∀ z, ¬ InfiniteAdj x z) ∧
      (∃ z, InfiniteAdj y z) ∧ x ≠ y := by
  obtain ⟨u,hu,alone⟩ := isolated_in_every_view w
  obtain ⟨v,z,hv,_,e⟩ := edge_in_every_view n w
  exact ⟨u,v,hu,hv,alone,⟨z,e⟩,fun eq => alone z (eq.symm ▸ e)⟩

/- IX. Product topology, full finite fibres, and the frontier of incidence. -/
def cylinderFibre {n} (w : Word n) (k : ℕ) :
    Word k ≃ {v : Word (n+k) // ∀ i, v (Fin.castAdd k i) = w i} where
  toFun t := ⟨Fin.append w t, Fin.append_left w t⟩
  invFun v i := v.val (Fin.natAdd n i)
  left_inv t := funext (Fin.append_right w t)
  right_inv v := by
    apply Subtype.ext
    have e : (fun i => v.val (Fin.castAdd k i)) = w := funext v.property
    exact (congrArg (fun u : Word n => Fin.append u (fun i => v.val (Fin.natAdd n i)))
      e.symm).trans Fin.append_castAdd_natAdd

theorem finite_fibre_count {n} (w : Word n) (k : ℕ) :
    Nat.card {v : Word (n+k) // ∀ i, v (Fin.castAdd k i) = w i} = 5^k := by
  rw [← Nat.card_congr (cylinderFibre w k),Nat.card_eq_fintype_card,word_count]

def inverseHomeomorph : Stream ≃ₜ Limit where
  toEquiv := inverseLimit
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n => continuous_pi fun i =>
      (continuous_apply (A := fun _ : ℕ => A) i.val)
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (continuous_apply (A := fun _ : Fin (i+1) => A) (Fin.last i)).comp
      ((continuous_apply (A := Word) (i+1)).comp continuous_subtype_val)

theorem cylinder_iff_view (x y : Stream) (n) :
    x ∈ cylinder y n ↔ view n x = view n y := by
  rw [mem_cylinder_iff]
  exact ⟨fun h => funext fun i => h i.val i.isLt,fun h i hi => congrFun h ⟨i,hi⟩⟩

def incident : Set Stream := {x | ∃ y, InfiniteAdj x y}

theorem mixed_open (U : Set Stream) (ho : IsOpen U) (x : Stream) (hx : x ∈ U) :
    (U ∩ incident).Nonempty ∧ (U ∩ incidentᶜ).Nonempty := by
  obtain ⟨_,⟨z,n,rfl⟩,_,sub⟩ := cylinder_basis.mem_nhds_iff.mp (ho.mem_nhds hx)
  obtain ⟨a,b,ha,hb,h0,h1,_⟩ := mixed_witness n (view n z)
  exact ⟨⟨b,sub ((cylinder_iff_view _ _ _).mpr hb),h1⟩,
    ⟨a,sub ((cylinder_iff_view _ _ _).mpr ha),fun ⟨y,e⟩ => h0 y e⟩⟩

theorem incidence_frontier : frontier incident = Set.univ := by
  rw [frontier_eq_closure_inter_closure]
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨mem_closure_iff.mpr fun U h hx => (mixed_open U h x hx).1,
         mem_closure_iff.mpr fun U h hx => (mixed_open U h x hx).2⟩

theorem refinement_exact (n) (x y : Word n) (ne : x ≠ y) :
    Adj n x y ↔ ∃ u v : Word (n+1), Adj (n+1) u v ∧ forget u = x ∧ forget v = y := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hx,hy⟩ := (exact_projection n x y ne).mp h
    have neq : view (n+1) a ≠ view (n+1) b :=
      fun eq => ne (hx.symm.trans ((congrArg forget eq).trans hy))
    exact ⟨_,_,(ha.2 (n+1)).resolve_left neq,hx,hy⟩
  · rintro ⟨u,v,⟨e,b,rfl,rfl⟩,rfl,rfl⟩
    rcases edge_projects n e with eq | ⟨d,h⟩
    · cases b with
      | false => exact (ne eq).elim
      | true => exact (ne eq.symm).elim
    · exact ⟨d,b,(h b).symm,(h (!b)).symm⟩

/- X. First and second positions. Bool is a label, not a time or a direction.
   The empty set is a placeholder for absent content, not metaphysical nothing. -/
def slot (b : Bool) : Bool × Set Unit := (b, ∅)

theorem same_content : (slot false).2 = (slot true).2 := rfl

theorem distinct_positions : slot false ≠ slot true := by
  intro h
  exact Bool.false_ne_true (congrArg Prod.fst h)

theorem no_content_decoder {T : Type} (f : Set Unit → T) :
    f (slot false).2 = f (slot true).2 := rfl

theorem empty_frontier : frontier (∅ : Set Stream) = ∅ := by simp

theorem swap_preserves_form (a b : Bool) : ((!a) ≠ (!b)) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem no_invariant_choice : ¬ ∃ b : Bool, (!b) = b := by decide

theorem invariant_readout_constant {T : Type} (f : Bool → T)
    (h : ∀ b, f (!b) = f b) : ∀ a b, f a = f b := by
  intro a b
  cases a <;> cases b
  · rfl
  · exact (h false).symm
  · exact h false
  · rfl

theorem two_codes_required {R : Type} [Fintype R] (write : Bool → R) (read : R → Bool)
    (ok : ∀ b, read (write b) = b) : 2 ≤ Fintype.card R := by
  have inj : Function.Injective write := Function.LeftInverse.injective ok
  simpa using Fintype.card_le_of_injective write inj

theorem one_bit_suffices :
    ∃ write read : Bool → Bool, ∀ b, read (write b) = b := ⟨id,id,fun _ => rfl⟩

theorem possible_erasure :
    ∃ update : Bool → Bool, false ≠ true ∧ update false = update true :=
  ⟨fun _ => false, Bool.false_ne_true, rfl⟩

/- XI. An extra rule: independent choices of a position at every depth.
   Compare two possible embeddings in the five-letter FI graph. -/
abbrev Bits (n : ℕ) := Fin n → Bool

theorem binary_count (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]

theorem binary_fibre_count {n} (w : Bits n) (k : ℕ) :
    Nat.card {v : Bits (n+k) // ∀ i, v (Fin.castAdd k i) = w i} = 2^k := by
  let e : Bits k ≃ {v : Bits (n+k) // ∀ i, v (Fin.castAdd k i) = w i} := {
    toFun := fun t => ⟨Fin.append w t, Fin.append_left w t⟩
    invFun := fun v i => v.val (Fin.natAdd n i)
    left_inv := fun t => funext (Fin.append_right w t)
    right_inv := by
      intro v
      apply Subtype.ext
      have hh : (fun i => v.val (Fin.castAdd k i)) = w := funext v.property
      exact (congrArg (fun u : Bits n => Fin.append u (fun i => v.val (Fin.natAdd n i)))
        hh.symm).trans Fin.append_castAdd_natAdd }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,binary_count]

theorem repeat_is_optional :
    ∃ next : Bool → Bool, ∀ a b : Bool, next a = next b := ⟨fun _ => false,fun _ _ => rfl⟩

def encode (a : A) (b : Bool) : A := if b then a else 0
def branch (a : A) (x : ℕ → Bool) : Stream := fun i => encode a (x i)

theorem branch_injective (a : A) (h : a ≠ 0) : Function.Injective (branch a) := by
  intro x y he
  funext i
  have hh : encode a (x i) = encode a (y i) := congrFun he i
  cases hx : x i <;> cases hy : y i <;> simp_all [encode, Ne.symm h]

theorem binary_scale (a : A) (w : List Bool) (x y : ℕ → Bool) :
    gap (prepend (w.map (encode a)) (branch a x)) (prepend (w.map (encode a)) (branch a y))
      = gap (branch a x) (branch a y) / 5 ^ w.length := by
  rw [scale_prefix,List.length_map]

def Uses (a : A) (x : Stream) : Prop := ∀ i, x i = 0 ∨ x i = a

theorem opposite_no_edge (n : ℕ) (u v : Word n)
    (hu : ∀ i, u i = 0 ∨ u i = 2) (hv : ∀ i, v i = 0 ∨ v i = 2) :
    ¬ Adj n u v := by
  induction n with
  | zero =>
    rintro ⟨e,_⟩
    exact isEmptyElim (α := Empty) e
  | succ n ih =>
    rintro ⟨e,b,rfl,rfl⟩
    change B ⊕ (A × Edge n) at e
    rcases e with i | ⟨d,i⟩
    · have h : ∀ e t, (side e t = 0 ∨ side e t = 2) →
          ¬ (side e (!t) = 0 ∨ side e (!t) = 2) := by decide
      exact h i b (hu 0) (hv 0)
    · apply ih (tip n i b) (tip n i (!b)) _ _ ⟨i,b,rfl,rfl⟩
      · intro j; simpa [tip,front] using hu j.succ
      · intro j; simpa [tip,front] using hv j.succ

theorem opposite_no_infinite_edge {x y : Stream} (hx : Uses 2 x) (hy : Uses 2 y) :
    ¬ InfiniteAdj x y := by
  rintro ⟨hne,h⟩
  obtain ⟨n,ne⟩ := finite_separation hne
  exact opposite_no_edge n _ _ (fun i => hx i.val) (fun i => hy i.val) ((h n).resolve_left ne)

theorem adjacent_has_edge :
    ∃ x y : Stream, Uses 1 x ∧ Uses 1 y ∧ InfiniteAdj x y := by
  refine ⟨_,_,?_,?_,ray_edge 0 false⟩ <;> intro i <;> cases i <;>
    first | exact Or.inl rfl | exact Or.inr rfl

theorem opposite_path_via_center :
    ∃ c : Word 1, Adj 1 (fun _ => 0) c ∧ Adj 1 c (fun _ => 2) := by
  have ends (i : B) (b : Bool) : tip 1 (rim i) b = (fun _ => side i b) := by
    funext j; fin_cases j; rfl
  exact ⟨fun _ => 4,⟨rim 4,false,ends 4 false,ends 4 true⟩,
    ⟨rim 6,true,ends 6 true,ends 6 false⟩⟩

/- XII. Relative records survive a simultaneous change of labels. -/
def relative (a b : Bool) : Bool := decide (a ≠ b)

theorem relative_swap (a b : Bool) : relative (!a) (!b) = relative a b := by
  cases a <;> cases b <;> rfl

theorem relative_complete (a b c d : Bool) :
    relative a b = relative c d ↔ (a = c ∧ b = d) ∨ (a = !c ∧ b = !d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def relativeWord {n : ℕ} (u : Bits (n+1)) : Bits n :=
  fun i => relative (u 0) (u i.succ)

theorem same_relative_record {n} (x y : Bits (n+1)) :
    relativeWord x = relativeWord y ↔ x = y ∨ x = (fun i => !(y i)) := by
  constructor
  · intro h
    have hr (i : Fin n) := (relative_complete (x 0) (x i.succ) (y 0) (y i.succ)).mp
      (congrFun h i)
    by_cases h0 : x 0 = y 0
    · left; funext i; refine Fin.cases h0 (fun j => ?_) i
      rcases hr j with h1 | h2
      · exact h1.2
      · exact (no_invariant_choice ⟨y 0,h2.1.symm.trans h0⟩).elim
    · right; funext i; refine Fin.cases ?_ (fun j => ?_) i
      · cases ha : x 0 <;> cases hb : y 0 <;> simp_all
      · exact ((hr j).resolve_left (fun e => h0 e.1)).2
  · rintro (rfl | rfl)
    · rfl
    · exact funext fun _ => relative_swap _ _

theorem every_relative_record (n) : Function.Surjective (@relativeWord n) := by
  intro w
  refine ⟨Fin.cons (α := fun _ => Bool) false w, ?_⟩
  funext i
  simp only [relativeWord,Fin.cons_zero,Fin.cons_succ]
  cases w i <;> rfl

theorem relative_count (n : ℕ) :
    Nat.card (Set.range (@relativeWord n)) = 2^n := by
  rw [Set.range_eq_univ.mpr (every_relative_record n), Nat.card_congr (Equiv.Set.univ _),
    Nat.card_eq_fintype_card,binary_count]

theorem two_slots_cannot_hold_four :
    ¬ ∃ write : Bits 2 → Bool, Function.Injective write := by
  rintro ⟨w,inj⟩
  have h := Fintype.card_le_of_injective w inj
  rw [binary_count, Fintype.card_bool] at h
  omega

/- XIII. Two observational scenarios. A single binary readout is not a
   physical metric, a quantum state, or an experiment on spacetime. -/
theorem shorter_view {m n : ℕ} (le : m ≤ n) {x y : Stream}
    (h : view n x = view n y) : view m x = view m y :=
  funext fun i => congrFun h ⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩

def signal (n : ℕ) (x y : Stream) : Bool := decide (view n x ≠ view n y)

theorem signal_monotone {m n : ℕ} (le : m ≤ n) (x y : Stream)
    (h : signal m x y = true) : signal n x y = true := by
  simp only [signal,decide_eq_true_eq] at h ⊢
  exact fun e => h (shorter_view le e)

def setting (n : ℕ) (bit : Bool) := if bit then n+1 else n
def varyingInput (n : ℕ) (x y : Stream) (t : ℕ → Bool) (i : ℕ) :=
  signal (n+1) x (if t i then y else x)
def varyingAccess (n : ℕ) (x y : Stream) (t : ℕ → Bool) (i : ℕ) :=
  signal (setting n (t i)) x y

theorem same_trace {n : ℕ} {x y : Stream} (lo : view n x = view n y)
    (hi : view (n+1) x ≠ view (n+1) y) (t : ℕ → Bool) :
    varyingInput n x y t = t ∧ varyingAccess n x y t = t := by
  constructor
  · funext i
    unfold varyingInput
    cases t i <;> simp [signal,hi]
  · funext i
    unfold varyingAccess
    cases t i <;> simp [setting,signal,hi,lo]

theorem any_trace_two_models (n : ℕ) (w : Word n) :
    ∃ x y, view n x = w ∧ view n y = w ∧ x ≠ y ∧
      ∀ t, varyingInput n x y t = t ∧ varyingAccess n x y t = t := by
  obtain ⟨x,y,hx,hy,h⟩ := hidden_pair n w
  exact ⟨x,y,hx,hy,fun e => h (congrArg _ e), same_trace (hx.trans hy.symm) h⟩

theorem trace_alone_ambiguous {n : ℕ} {x y : Stream} (lo : view n x = view n y)
    (hi : view (n+1) x ≠ view (n+1) y) (t : ℕ → Bool) :
    ¬ ∃ classify : (ℕ → Bool) → Bool, classify (varyingInput n x y t) = true ∧
      classify (varyingAccess n x y t) = false := by
  obtain ⟨a,b⟩ := same_trace lo hi t
  rw [a,b]
  rintro ⟨_,h,g⟩
  exact Bool.false_ne_true (g.symm.trans h)

theorem settings_separate (n : ℕ) {t : ℕ → Bool} {i : ℕ} (h : t i = false) :
    setting n (t i) ≠ n+1 := by simp [h,setting]

/- XIV. A prefix guard accepts a proposed state iff the protected
   prefix agrees. It is an example of a regulator, not a theory of persons. -/
def guardStep (m : ℕ) (x proposal : Stream) : Stream :=
  if view m x = view m proposal then proposal else x

theorem accepted_exactly (m : ℕ) (x y : Stream) :
    guardStep m x y = y ↔ view m x = view m y := by
  unfold guardStep; split
  · simp_all
  · rename_i h
    exact ⟨fun e => congrArg (view m) e, fun e => (h e).elim⟩

theorem guard_preserves (m : ℕ) (x y : Stream) :
    view m (guardStep m x y) = view m x := by
  unfold guardStep; split
  · exact Eq.symm ‹_›
  · rfl

theorem guard_history (m : ℕ) (x : Stream) (proposals : List Stream) :
    view m (proposals.foldl (guardStep m) x) = view m x := by
  induction proposals generalizing x with
  | nil => rfl
  | cons y ys ih => exact (ih (guardStep m x y)).trans (guard_preserves m x y)

theorem distinct_successors (m : ℕ) (x : Stream) :
    ∃ y z, y ≠ z ∧ guardStep m x y = y ∧ guardStep m x z = z := by
  obtain ⟨y,z,hy,hz,h⟩ := hidden_pair m (view m x)
  exact ⟨y,z,fun e => h (congrArg _ e),(accepted_exactly _ _ _).mpr hy.symm,
    (accepted_exactly _ _ _).mpr hz.symm⟩

theorem guard_can_change_incidence (m : ℕ) (w : Word m) :
    ∃ x y, view m x = w ∧ guardStep m x y = y ∧ x ∉ incident ∧ y ∈ incident := by
  obtain ⟨x,y,hx,hy,h0,h1,_⟩ := mixed_witness m w
  exact ⟨x,y,hx,(accepted_exactly _ _ _).mpr (hx.trans hy.symm),
    fun ⟨z,e⟩ => h0 z e,h1⟩

theorem memory_needed (m : ℕ) (x : Stream) :
    ¬ ∃ read : Word m → Prop, ∀ y, read (view m y) ↔ view (m+1) y = view (m+1) x := by
  obtain ⟨a,b,ha,hb,h⟩ := hidden_pair m (view m x)
  rintro ⟨read,ok⟩
  have t := (ok x).mpr rfl
  exact h (((ok a).mp (ha.symm ▸ t)).trans ((ok b).mp (hb.symm ▸ t)).symm)

/- XV. Exact prefix observability and topological boundary.
   The uniform bound uses compactness of the product of finite alphabets. -/
def Readable (S : Set Stream) : Prop :=
  ∃ n, ∃ read : Word n → Prop, ∀ x, read (view n x) ↔ x ∈ S

theorem local_decision_iff (S : Set Stream) (x : Stream) :
    (∃ n, ∀ y, view n y = view n x → (y ∈ S ↔ x ∈ S)) ↔ x ∉ frontier S := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · rintro ⟨n,h⟩ ⟨hi,ho⟩
    have op := (cylinder_clopen x n).2
    obtain ⟨a,ha,sa⟩ := mem_closure_iff.mp hi _ op (self_mem_cylinder x n)
    obtain ⟨b,hb,sb⟩ := mem_closure_iff.mp ho _ op (self_mem_cylinder x n)
    exact sb ((h b ((cylinder_iff_view _ _ _).mp hb)).mpr
      ((h a ((cylinder_iff_view _ _ _).mp ha)).mp sa))
  · intro hn
    by_contra he
    apply hn
    have both (U : Set Stream) (op : IsOpen U) (hx : x ∈ U) :
        (U ∩ S).Nonempty ∧ (U ∩ Sᶜ).Nonempty := by
      obtain ⟨_,⟨z,n,rfl⟩,hz,sub⟩ := cylinder_basis.mem_nhds_iff.mp (op.mem_nhds hx)
      have ex : ∃ y, view n y = view n x ∧ ¬ (y ∈ S ↔ x ∈ S) := by
        by_contra! h
        exact he ⟨n,h⟩
      obtain ⟨y,hy,miss⟩ := ex
      have hyU := sub ((cylinder_iff_view _ _ _).mpr
        (hy.trans ((cylinder_iff_view _ _ _).mp hz)))
      by_cases h : x ∈ S
      · exact ⟨⟨x,hx,h⟩,⟨y,hyU,fun sy => miss (iff_of_true sy h)⟩⟩
      · have sy : y ∈ S := by
          by_contra e
          exact miss (iff_of_false e h)
        exact ⟨⟨y,hyU,sy⟩,⟨x,hx,h⟩⟩
    exact ⟨mem_closure_iff.mpr fun U h hx => (both U h hx).1,
      mem_closure_iff.mpr fun U h hx => (both U h hx).2⟩

theorem readable_iff_empty_frontier (S : Set Stream) :
    Readable S ↔ frontier S = ∅ := by
  constructor
  · rintro ⟨n,r,h⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x
    exact (local_decision_iff S x).mp ⟨n,fun y e => by rw [← h y,← h x,e]⟩
  · intro hf
    have h : ∀ x : Stream, ∃ n, ∀ y, view n y = view n x → (y ∈ S ↔ x ∈ S) :=
      fun x => (local_decision_iff S x).mpr (by simp [hf])
    choose size hs using h
    obtain ⟨t,cover⟩ := isCompact_univ.elim_finite_subcover
      (fun x : Stream => cylinder x (size x)) (fun x => (cylinder_clopen x _).2)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,self_mem_cylinder _ _⟩)
    refine ⟨t.sup size, (answer_iff _ _).mpr ?_⟩
    intro x y he
    obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
    have hx := (cylinder_iff_view _ _ _).mp hxz
    have hy := (shorter_view (Finset.le_sup (f := size) hz) he.symm).trans hx
    exact (hs z x hx).trans (hs z y hy).symm

theorem no_local_incidence_decision (x : Stream) :
    ¬ ∃ n, ∀ y, view n y = view n x → (y ∈ incident ↔ x ∈ incident) := by
  rw [local_decision_iff,incidence_frontier]
  simp

theorem cylinder_readable (x : Stream) (m : ℕ) : Readable (cylinder x m) :=
  (readable_iff_empty_frontier _).mpr (cylinder_frontier x m)

/- XVI. A classical two-site metric and a calibrated binary threshold.
   No quantization or gravitational law is assumed. -/
def siteDist (d : ℕ) (a b : Bool) := if a = b then 0 else d

theorem site_metric (d : ℕ) (hd : 0 < d) (a b c : Bool) :
    (siteDist d a b = 0 ↔ a = b) ∧ siteDist d a b = siteDist d b a ∧
    siteDist d a c ≤ siteDist d a b + siteDist d b c := by
  cases a <;> cases b <;> cases c <;> simp [siteDist] <;> omega

def detect (d radius : ℕ) := decide (siteDist d false true ≤ radius)
def dynamicLength (b : Bool) : ℕ := if b then 1 else 2
def variableRadius (b : Bool) : ℕ := if b then 2 else 1

theorem identical_sensor_streams (t : ℕ → Bool) :
    (fun i => detect (dynamicLength (t i)) 1) = t ∧
    (fun i => detect 2 (variableRadius (t i))) = t := by
  constructor <;> funext i <;> cases t i <;> rfl

theorem calibration_witness {b : Bool} (h : b = true) :
    detect (dynamicLength b) 1 = detect 2 (variableRadius b) ∧
    (1 : ℕ) ≠ variableRadius b := by subst b; decide

theorem fixed_setup_constant (d r : ℕ) (i j : ℕ)
    (trace : ℕ → Bool) (fixed : ∀ k, trace k = detect d r) : trace i = trace j :=
  (fixed i).trans (fixed j).symm

theorem scaling_invisible (d r k : ℕ) (hk : 0 < k) :
    detect (k*d) (k*r) = detect d r := by
  simp [detect,siteDist, Nat.mul_le_mul_left_iff hk]

/- XVII. Scope of the connected-space lemma in BS-01. -/
theorem bs_boundary {X : Type} [TopologicalSpace X] [ConnectedSpace X] (S : Set X)
    (inh : S.Nonempty) (proper : S ≠ Set.univ) : frontier S ≠ ∅ :=
  fun h => proper ((isClopen_iff_frontier_eq_empty.mpr h).eq_univ inh)

theorem cylinder_proper (x : Stream) (n : ℕ) :
    cylinder x (n+1) ≠ Set.univ := by
  obtain ⟨a,b,_,_,hne⟩ := hidden_pair n (view n x)
  intro h
  have all (y : Stream) := (cylinder_iff_view y x (n+1)).mp
    (show y ∈ cylinder x (n+1) by rw [h]; trivial)
  exact hne ((all a).trans (all b).symm)

theorem address_space_not_connected : ¬ ConnectedSpace Stream := by
  intro hc
  letI : ConnectedSpace Stream := hc
  let x : Stream := fun _ => 4
  exact bs_boundary (cylinder x 1) ⟨x,self_mem_cylinder _ _⟩ (cylinder_proper x 0)
    (cylinder_frontier x 1)

theorem address_access_no_reversal (x y : Stream) (depth : ℕ → ℕ)
    (grows : Monotone depth) {i j : ℕ} (h : i ≤ j) :
    signal (depth i) x y = true → signal (depth j) x y = true :=
  signal_monotone (grows h) x y

/- XVIII. Feed the two instruments to the same deterministic observer.
   The state can include arbitrary memory. No other input is provided. -/
def observerRun {M : Type} (update : M → Bool → M) (initial : M)
    (input : ℕ → Bool) : ℕ → M
  | 0 => initial
  | n+1 => update (observerRun update initial input n) (input n)

theorem same_memory_from_prefix {M : Type} (update : M → Bool → M)
    (initial : M) (a b : ℕ → Bool) (n : ℕ) (h : ∀ i < n, a i = b i) :
    observerRun update initial a n = observerRun update initial b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [observerRun, observerRun, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self _)]

def sensorA (t : ℕ → Bool) (i : ℕ) := detect (dynamicLength (t i)) 1
def sensorB (t : ℕ → Bool) (i : ℕ) := detect 2 (variableRadius (t i))

theorem sensor_memory_equal {M : Type} (update : M → Bool → M)
    (initial : M) (t : ℕ → Bool) (n : ℕ) :
    observerRun update initial (sensorA t) n = observerRun update initial (sensorB t) n := by
  have a : sensorA t = t := (identical_sensor_streams t).1
  have b : sensorB t = t := (identical_sensor_streams t).2
  exact same_memory_from_prefix update initial _ _ _ (fun i _ => congrFun (a.trans b.symm) i)

def guardInput (m : ℕ) (proposal : Bool → Stream) (x : Stream) (bit : Bool) :=
  guardStep m x (proposal bit)

theorem sensor_guard_continuity (m : ℕ) (proposal : Bool → Stream)
    (x : Stream) (t : ℕ → Bool) (n : ℕ) :
    let run := observerRun (guardInput m proposal) x
    run (sensorA t) n = run (sensorB t) n ∧
    view m (run (sensorA t) n) = view m x ∧ view m (run (sensorB t) n) = view m x := by
  have preserved (s : ℕ → Bool) (k : ℕ) :
      view m (observerRun (guardInput m proposal) x s k) = view m x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [observerRun, guardInput, guard_preserves, ih]
  exact ⟨sensor_memory_equal _ _ _ _, preserved _ _, preserved _ _⟩

/- XIX. A moving cut on the line. The marks c-h and c+h carry roles.
   The cut is the frontier of an open ray. Separation is a further property. -/
def straddles (h c b : ℝ) : Prop := c - h < b ∧ b < c + h

def clearance (h e : ℝ) : ℝ := h - |e|

noncomputable def cutMove (k h c b : ℝ) : ℝ :=
  b + k * (((c + h) - b) - (b - (c - h))) / 2

def nextError (k e u : ℝ) : ℝ := (1-k) * e - u

theorem cut_frontier (b : ℝ) : frontier (Set.Iio b) = {b} := frontier_Iio

theorem clearance_iff (h c b : ℝ) : straddles h c b ↔ 0 < clearance h (b-c) := by
  rw [clearance, sub_pos, abs_lt, straddles]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem clearance_nearest (h c b : ℝ) :
    clearance h (b-c) = min (b-(c-h)) ((c+h)-b) := by
  by_cases q : c ≤ b
  · rw [clearance, abs_of_nonneg (sub_nonneg.mpr q), min_eq_right (by linarith)]
    ring
  · rw [clearance, abs_of_neg (sub_neg.mpr (lt_of_not_ge q)), min_eq_left (by linarith)]
    ring

theorem feedback_identity (k h c b u : ℝ) :
    cutMove k h c b - (c+u) = nextError k (b-c) u := by
  unfold cutMove nextError
  ring

theorem common_shift (k h c b a : ℝ) :
    cutMove k h (c+a) (b+a) = cutMove k h c b + a ∧
    clearance h ((b+a)-(c+a)) = clearance h (b-c) := by
  constructor
  · unfold cutMove
    ring
  · rw [add_sub_add_right_eq_sub]

theorem cut_survives_loss (h : ℝ) (hh : 0 < h) :
    frontier (Set.Iio (0 : ℝ)) = {0} ∧ straddles h 0 0 ∧ ¬ straddles h h 0 := by
  exact ⟨cut_frontier _, ⟨by linarith, by linarith⟩, fun hyp => by linarith [hyp.1]⟩

theorem separation_between_frames (h c₀ c₁ b₀ b₁ t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (p : straddles h c₀ b₀) (q : straddles h c₁ b₁) :
    straddles h ((1-t)*c₀+t*c₁) ((1-t)*b₀+t*b₁) := by
  have mix (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < (1-t)*x + t*y := by
    rcases eq_or_lt_of_le ht with eq | pos
    · rw [← eq]; simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hx.le) (mul_pos pos hy)
  constructor
  · linarith [mix _ _ (sub_pos.mpr p.1) (sub_pos.mpr q.1)]
  · linarith [mix _ _ (sub_pos.mpr p.2) (sub_pos.mpr q.2)]

/- XX. Exact worst-case bound. Mark displacement is unknown when the
   controller acts. The recurrence remains defined even after a failure. -/
def cutRun (k initial : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | n+1 => nextError k (cutRun k initial u n) (u n)

theorem one_step_clearance (k h e u : ℝ) (hk : k < 1) :
    (1-k) * clearance h e + (k*h - |u|) ≤ clearance h (nextError k e u) := by
  have z := abs_sub ((1-k)*e) u
  rw [abs_mul, abs_of_pos (sub_pos.mpr hk)] at z
  unfold clearance nextError
  linarith

theorem all_steps_separate (k h e : ℝ) (hk : k < 1) (he : 0 < clearance h e)
    (u : ℕ → ℝ) (limit : ∀ i, |u i| ≤ k*h) (n : ℕ) :
    0 < clearance h (cutRun k e u n) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [cutRun]
    exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hk) ih)
      (sub_nonneg.mpr (limit n))) (one_step_clearance _ _ _ _ hk)

theorem uniform_reserve (k h D : ℝ) (hk : 0 < k) (hk' : k < 1) (hd : 0 ≤ D)
    (u : ℕ → ℝ) (limit : ∀ i, |u i| ≤ D) (n : ℕ) :
    h - D/k ≤ clearance h (cutRun k 0 u n) := by
  induction n with
  | zero =>
    simp only [cutRun, clearance, abs_zero]
    exact sub_le_sub_left (div_nonneg hd hk.le) h
  | succ n ih =>
    rw [cutRun]
    refine le_trans ?_ (one_step_clearance _ _ _ _ hk')
    have step := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hk'.le)
    linarith [limit n, mul_div_cancel₀ D hk.ne']

theorem constant_drift (k D : ℝ) (hk : 0 < k) (n : ℕ) :
    cutRun k 0 (fun _ => D) n = (D/k) * (1-k)^n - D/k := by
  induction n with
  | zero => simp [cutRun]
  | succ n ih =>
    rw [cutRun, nextError, ih, pow_succ]
    linarith [mul_div_cancel₀ D hk.ne']

open Filter Topology in
theorem drift_limit (k D : ℝ) (hk : 0 < k) (hk' : k < 1) :
    Tendsto (cutRun k 0 (fun _ => D)) atTop (𝓝 (-(D/k))) := by
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr hk').le
    (show 1-k < 1 by linarith)
  rw [show cutRun k 0 (fun _ => D) = (fun n : ℕ => D/k*(1-k)^n-D/k)
    from funext (constant_drift _ _ hk)]
  simpa only [mul_zero, zero_sub] using (p.const_mul (D/k)).sub_const (D/k)

theorem overload_loses (k h D : ℝ) (hk : 0 < k) (hk' : k < 1) (over : k*h < D) :
    ∃ n, clearance h (cutRun k 0 (fun _ => D) n) < 0 := by
  by_contra! hsafe
  have below := ge_of_tendsto (drift_limit k D hk hk') (b := -h)
    (Filter.Eventually.of_forall fun i => (abs_le.mp (sub_nonneg.mp (hsafe i))).1)
  have := (lt_div_iff₀ hk).mpr (show h*k < D by linarith)
  linarith

theorem exact_drift_threshold (k h D : ℝ) (hk : 0 < k) (hk' : k < 1)
    (hh : 0 < h) (hd : 0 ≤ D) :
    (∀ u : ℕ → ℝ, (∀ i, |u i| ≤ D) → ∀ n, 0 < clearance h (cutRun k 0 u n)) ↔
      D ≤ k*h := by
  constructor
  · intro ok
    by_contra! bad
    obtain ⟨n,hn⟩ := overload_loses k h D hk hk' bad
    exact (ok (fun _ => D) (fun _ => le_of_eq (abs_of_nonneg hd)) n).not_ge hn.le
  · intro bound u lim n
    exact all_steps_separate _ _ _ hk' (by simpa [clearance] using hh)
      u (fun i => (lim i).trans bound) n

theorem critical_clearance (k h : ℝ) (hk : 0 < k) (hk' : k < 1) (hh : 0 < h)
    (n : ℕ) : clearance h (cutRun k 0 (fun _ => k*h) n) = h*(1-k)^n := by
  rw [clearance, constant_drift k _ hk, mul_div_cancel_left₀ h hk.ne']
  have pow_bound := pow_le_one₀ (sub_pos.mpr hk').le (show 1-k ≤ 1 by linarith) (n := n)
  have le : h*(1-k)^n ≤ h := by simpa using mul_le_mul_of_nonneg_left pow_bound hh.le
  rw [abs_of_nonpos (sub_nonpos.mpr le)]
  ring

open Filter Topology in
theorem critical_vanishing (k h : ℝ) (hk : 0 < k) (hk' : k < 1) (hh : 0 < h) :
    (∀ n, 0 < clearance h (cutRun k 0 (fun _ => k*h) n)) ∧
    Tendsto (fun n => clearance h (cutRun k 0 (fun _ => k*h) n)) atTop (𝓝 0) := by
  constructor
  · intro n
    rw [critical_clearance _ _ hk hk' hh]
    exact mul_pos hh (pow_pos (sub_pos.mpr hk') _)
  · simp only [critical_clearance k h hk hk' hh]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr hk').le
      (show 1-k < 1 by linarith)).const_mul h

theorem positive_reserve_iff (k h D : ℝ) (hk : 0 < k) (hk' : k < 1)
    (hh : 0 < h) (hd : 0 ≤ D) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ → ℝ, (∀ i, |u i| ≤ D) →
      ∀ n, δ ≤ clearance h (cutRun k 0 u n)) ↔ D < k*h := by
  constructor
  · rintro ⟨δ, pos, ok⟩
    have le := (exact_drift_threshold k h D hk hk' hh hd).mp
      (fun u lim n => pos.trans_le (ok u lim n))
    refine lt_of_le_of_ne le ?_
    intro eq
    subst D
    have all := ok (fun _ => k*h) (fun _ => le_of_eq (abs_of_nonneg hd))
    have no := ge_of_tendsto (critical_vanishing k h hk hk' hh).2
      (Filter.Eventually.of_forall all)
    exact pos.not_ge no
  · intro small
    exact ⟨h - D/k, sub_pos.mpr ((div_lt_iff₀ hk).mpr (by linarith)),
      fun u lim n => uniform_reserve k h D hk hk' hd u lim n⟩

theorem recovery_after_loss :
    let u : ℕ → ℝ := fun i => if i < 2 then 3/4 else 0
    clearance 1 (cutRun (1/2) 0 u 2) = -1/8 ∧
    clearance 1 (cutRun (1/2) 0 u 3) = 7/16 := by
  norm_num [cutRun, nextError, clearance, abs_of_neg]

noncomputable def recoverySegment (t : ℝ) : ℝ :=
  let err := cutRun (1/2) 0 (fun i => if i < 2 then 3/4 else 0)
  if t ≤ 2 then (2-t)*err 1 + (t-1)*err 2 else (3-t)*err 2 + (t-2)*err 3

theorem recovery_interval (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 3) :
    clearance 1 (recoverySegment t) ≤ 0 ↔ 5/3 ≤ t ∧ t ≤ 20/9 := by
  unfold clearance recoverySegment
  norm_num [cutRun, nextError]
  split
  · rw [abs_of_nonpos (by linarith)]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨_,_⟩; linarith
  · rw [abs_of_nonpos (by linarith)]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨_,_⟩; linarith

/- XXI. What must be sensed? Each action is chosen before the next
   displacement. One direction bit uses a fixed choice for zero error. -/
def keepsCut (h D : ℝ) (act : ℝ → ℝ) : Prop :=
  ∀ e u : ℝ, |e| < h → |u| ≤ D → |e + act e - u| < h

noncomputable def leftBit (e : ℝ) : Bool := decide (e < 0)

noncomputable def bitMove (h : ℝ) (bit : Bool) : ℝ := if bit then h/2 else -(h/2)

theorem no_blind_action (h D a : ℝ) (hh : 0 < h) (hd : 0 < D) :
    ¬ keepsCut h D (fun _ => a) := by
  intro ok
  have z := abs_lt.mp (ok 0 (-D) (by simpa) (by simp [abs_of_pos hd]))
  have w := abs_lt.mp (ok 0 D (by simpa) (le_of_eq (abs_of_pos hd)))
  by_cases ha : 0 ≤ a
  · have p : |h-a-D| < h := abs_lt.mpr ⟨by linarith [z.2], by linarith⟩
    have r := (abs_lt.mp (ok _ (-D) p (by simp [abs_of_pos hd]))).2
    linarith
  · have p : |-h-a+D| < h := abs_lt.mpr ⟨by linarith, by linarith [w.1]⟩
    have r := (abs_lt.mp (ok _ D p (le_of_eq (abs_of_pos hd)))).1
    linarith

theorem direction_suffices (h D : ℝ) (small : D < h/2) :
    keepsCut h D (fun e => bitMove h (leftBit e)) := by
  intro e u he hu
  obtain ⟨hl,hr⟩ := abs_lt.mp he
  obtain ⟨lo,hi⟩ := abs_le.mp hu
  by_cases s : e < 0
  · simp only [bitMove,leftBit,decide_eq_true s, if_true]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · simp only [bitMove,leftBit,decide_eq_false s, Bool.false_eq_true, if_false]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem direction_threshold (h D : ℝ) (hh : 0 < h) (hd : 0 ≤ D) :
    (∃ f : Bool → ℝ, keepsCut h D (fun e => f (leftBit e))) ↔ D < h/2 := by
  constructor
  · rintro ⟨f,ok⟩
    by_contra! bad
    have hz : leftBit 0 = false := by simp [leftBit]
    have p := (abs_lt.mp (ok 0 D (by simpa) (le_of_eq (abs_of_nonneg hd)))).1
    have q := (abs_lt.mp (ok 0 (-D) (by simpa) (by simp [abs_of_nonneg hd]))).2
    simp only [hz] at p q
    let x := h - f false - D
    have hx : 0 < x := by unfold x; linarith
    have inside : |x| < h := by rw [abs_of_pos hx]; unfold x; linarith
    have r := (abs_lt.mp (ok x (-D) inside (by simp [abs_of_nonneg hd]))).2
    simp only [show leftBit x = false by simp [leftBit, not_lt.mpr hx.le]] at r
    unfold x at r
    linarith
  · exact fun small => ⟨bitMove h, direction_suffices _ _ small⟩

end Point

/- Audit of every named theorem plus four equivalences. -/
#print axioms Point.word_count
#print axioms Point.forget_view
#print axioms Point.forget_extend
#print axioms Point.five_extensions
#print axioms Point.coherent_read
#print axioms Point.all_views_determine
#print axioms Point.view_onto
#print axioms Point.hidden_pair
#print axioms Point.no_uniform_depth
#print axioms Point.finite_separation
#print axioms Point.cylinder_clopen
#print axioms Point.cylinder_basis
#print axioms Point.copy_iff
#print axioms Point.push_injective
#print axioms Point.first_shift
#print axioms Point.gap_zero
#print axioms Point.gap_symm
#print axioms Point.gap_nonneg
#print axioms Point.ultrametric
#print axioms Point.scale_one
#print axioms Point.scale_prefix
#print axioms Point.judgment_requires_distinction
#print axioms Point.comparison_requires_distinction
#print axioms Point.no_conclusion_from_attempt_alone
#print axioms Point.invisible_neighbor
#print axioms Point.no_finite_equality_test
#print axioms Point.binary_arc
#print axioms Point.binary_minimum
#print axioms Point.base_simple
#print axioms Point.spokes
#print axioms Point.head_front
#print axioms Point.front_eq
#print axioms Point.edge_count
#print axioms Point.no_loops
#print axioms Point.unique_edge
#print axioms Point.invariant_constant
#print axioms Point.connected
#print axioms Point.ker_grad
#print axioms Point.grad_nullity
#print axioms Point.cycle_rank
#print axioms Point.tenth_level
#print axioms Point.forget_front
#print axioms Point.edge_projects
#print axioms Point.view_push
#print axioms Point.inside_iff
#print axioms Point.fractal_interface
#print axioms Point.fractal_prefix
#print axioms Point.ray_edge
#print axioms Point.lift_edge
#print axioms Point.exact_projection
#print axioms Point.central_tip
#print axioms Point.central_isolated
#print axioms Point.limit_disconnected
#print axioms Point.cylinder_frontier
#print axioms Point.frequent_center_isolated
#print axioms Point.isolated_in_every_view
#print axioms Point.edge_in_every_view
#print axioms Point.no_local_incidence_test
#print axioms Point.clopen_with_crossing
#print axioms Point.recover_faces
#print axioms Point.faces_injective
#print axioms Point.faces_are_cycles
#print axioms Point.filled_no_residual_cycles
#print axioms Point.outer_boundary
#print axioms Point.real_boundary
#print axioms Point.answer_iff
#print axioms Point.equality_iff_injective
#print axioms Point.mixed_witness
#print axioms Point.finite_fibre_count
#print axioms Point.cylinder_iff_view
#print axioms Point.mixed_open
#print axioms Point.incidence_frontier
#print axioms Point.refinement_exact
#print axioms Point.same_content
#print axioms Point.distinct_positions
#print axioms Point.no_content_decoder
#print axioms Point.empty_frontier
#print axioms Point.swap_preserves_form
#print axioms Point.no_invariant_choice
#print axioms Point.invariant_readout_constant
#print axioms Point.two_codes_required
#print axioms Point.one_bit_suffices
#print axioms Point.possible_erasure
#print axioms Point.binary_count
#print axioms Point.binary_fibre_count
#print axioms Point.repeat_is_optional
#print axioms Point.branch_injective
#print axioms Point.binary_scale
#print axioms Point.opposite_no_edge
#print axioms Point.opposite_no_infinite_edge
#print axioms Point.adjacent_has_edge
#print axioms Point.opposite_path_via_center
#print axioms Point.relative_swap
#print axioms Point.relative_complete
#print axioms Point.same_relative_record
#print axioms Point.every_relative_record
#print axioms Point.relative_count
#print axioms Point.two_slots_cannot_hold_four
#print axioms Point.shorter_view
#print axioms Point.signal_monotone
#print axioms Point.same_trace
#print axioms Point.any_trace_two_models
#print axioms Point.trace_alone_ambiguous
#print axioms Point.settings_separate
#print axioms Point.accepted_exactly
#print axioms Point.guard_preserves
#print axioms Point.guard_history
#print axioms Point.distinct_successors
#print axioms Point.guard_can_change_incidence
#print axioms Point.memory_needed
#print axioms Point.local_decision_iff
#print axioms Point.readable_iff_empty_frontier
#print axioms Point.no_local_incidence_decision
#print axioms Point.cylinder_readable
#print axioms Point.site_metric
#print axioms Point.identical_sensor_streams
#print axioms Point.calibration_witness
#print axioms Point.fixed_setup_constant
#print axioms Point.scaling_invisible
#print axioms Point.bs_boundary
#print axioms Point.cylinder_proper
#print axioms Point.address_space_not_connected
#print axioms Point.address_access_no_reversal
#print axioms Point.same_memory_from_prefix
#print axioms Point.sensor_memory_equal
#print axioms Point.sensor_guard_continuity
#print axioms Point.cut_frontier
#print axioms Point.clearance_iff
#print axioms Point.clearance_nearest
#print axioms Point.feedback_identity
#print axioms Point.common_shift
#print axioms Point.cut_survives_loss
#print axioms Point.separation_between_frames
#print axioms Point.one_step_clearance
#print axioms Point.all_steps_separate
#print axioms Point.uniform_reserve
#print axioms Point.constant_drift
#print axioms Point.drift_limit
#print axioms Point.overload_loses
#print axioms Point.exact_drift_threshold
#print axioms Point.critical_clearance
#print axioms Point.critical_vanishing
#print axioms Point.positive_reserve_iff
#print axioms Point.recovery_after_loss
#print axioms Point.recovery_interval
#print axioms Point.no_blind_action
#print axioms Point.direction_suffices
#print axioms Point.direction_threshold
#print axioms Point.inverseLimit
#print axioms Point.fibreEquiv
#print axioms Point.inverseHomeomorph
#print axioms Point.cylinderFibre
