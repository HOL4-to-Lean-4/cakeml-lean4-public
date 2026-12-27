import CakeML.Compiler.Printing.AddPrintVals

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace printTweaks
open HOL
open addPrintVals (type_names val_prints)
open ast (App Con Dlet Ident Lit NoLocs Opapp Opderef Pany StrLit dec exp locs op pat)
open infer (extend_dec_ienv inf_env infer_ds infer_st init_infer_state)
open ml_monadBase (M_failure M_success exc)
open mlstring (implode mlstring strcat)
open typeDecToPP (add_pp_decs)

/- HOL4: ∀s. print_failure_message s =
      Dlet NoLocs Pany
        (App Opapp
           [Var (Short «print_pp»); App Opapp [Var (Long «PrettyPrinter» (Short «failure_message»)); Lit (StrLit s)]]) -/
def print_failure_message (s : mlstring) : dec :=
  Dlet NoLocs Pany
    (App Opapp
      [Ident («namespace».Short (implode (lit "print_pp"))),
        App Opapp
          [Ident
              («namespace».Long (implode (lit "PrettyPrinter")) («namespace».Short (implode (lit "failure_message")))),
            Lit (StrLit s)]])

/- HOL4: ∀s decs_ext st.
    add_err_message s decs_ext st =
    (let
       (ienv,inf_st) = st;
       pmsg = [print_failure_message s]
     in
       case infer_ds ienv pmsg inf_st of
         (M_success msg_ienv,inf_st2) => (pmsg ++ decs_ext,extend_dec_ienv msg_ienv ienv,inf_st2)
       | (M_failure v3,inf_st2) => (decs_ext,ienv,inf_st)) -/
def add_err_message (s : mlstring) (decs_ext : List dec) (st : inf_env × infer_st) : List dec × inf_env × infer_st :=
  let (ienv, inf_st) := st;
  let pmsg := [print_failure_message s];
  match infer_ds ienv pmsg inf_st with
  | (v, inf_st2) =>
    match v with
    | .M_success msg_ienv => (APPEND pmsg decs_ext, extend_dec_ienv msg_ienv ienv, inf_st2)
    | .M_failure _ => (decs_ext, ienv, inf_st)

/- HOL4: (∀st nm decs_ext.
     add_print_from_opts nm [] (decs_ext,st) = add_err_message («exhausted print options for » ^ nm) decs_ext st) ∧
  ∀xs st print_opt nm decs_ext.
    add_print_from_opts nm (print_opt::xs) (decs_ext,st) =
    (let
       (ienv,inf_st) = st
     in
       case infer_ds ienv [print_opt] inf_st of
         (M_success ienv2,inf_st2) => (print_opt::decs_ext,extend_dec_ienv ienv2 ienv,inf_st2)
       | (M_failure x,inf_st2) =>
         (let
            (decs_ext',st') = add_err_message («adding val pretty-print: » ^ SND x) decs_ext st
          in
            add_print_from_opts nm xs (decs_ext',st'))) -/
def add_print_from_opts : mlstring → List dec → List dec × inf_env × infer_st → List dec × inf_env × infer_st
  | nm, [], (decs_ext, st) =>
    add_err_message (strcat (implode (lit "exhausted print options for ")) nm) decs_ext st
  | nm, print_opt :: xs, (decs_ext, st) =>
    let (ienv, inf_st) := st;
    match infer_ds ienv [print_opt] inf_st with
    | (v, inf_st2) =>
      match v with
      | .M_success ienv2 => (print_opt :: decs_ext, extend_dec_ienv ienv2 ienv, inf_st2)
      | .M_failure x =>
        let (decs_ext', st') :=
          add_err_message (strcat (implode (lit "adding val pretty-print: ")) (Prod.snd x)) decs_ext st;
        add_print_from_opts nm xs (decs_ext', st')

/- HOL4: (∀decs_plus_st. add_prints_from_opts [] decs_plus_st = decs_plus_st) ∧
  ∀xs opts nm decs_plus_st.
    add_prints_from_opts ((nm,opts)::xs) decs_plus_st =
    add_prints_from_opts xs (add_print_from_opts nm opts decs_plus_st) -/
def add_prints_from_opts : List (mlstring × List dec) → List dec × inf_env × infer_st → List dec × inf_env × infer_st
  | [], decs_plus_st => decs_plus_st
  | (nm, opts) :: xs, decs_plus_st => add_prints_from_opts xs (add_print_from_opts nm opts decs_plus_st)

/- HOL4: ∀st decs.
    add_print_features st decs =
    (let
       (tn,ienv,next_id) = st;
       decs2 = add_pp_decs tn.pp_fixes decs
     in
       case infer_ds ienv decs2 (init_infer_state <|next_id := next_id|>) of
         (M_success decs_ienv,inf_st) =>
           (let
              (prints,tn2) = val_prints tn ienv decs_ienv;
              ienv2 = extend_dec_ienv decs_ienv ienv;
              (print_decs_ext,i_st) = add_prints_from_opts prints ([],ienv2,inf_st)
            in
              M_success (decs2 ++ REVERSE print_decs_ext,tn2,i_st))
       | (M_failure x,inf_st) =>
         case infer_ds ienv decs (init_infer_state <|next_id := next_id|>) of
           (M_success ienv3,inf_st3) =>
             (let
                (decs_ext,i_st) =
                  add_err_message («adding type pp funs: » ^ SND x) [] (extend_dec_ienv ienv3 ienv,inf_st3)
              in
                M_success (decs ++ REVERSE decs_ext,tn,i_st))
         | (M_failure v3,inf_st3) => M_failure v3) -/
def add_print_features (st : type_names × inf_env × Nat) (decs : List dec) : exc (List dec × type_names × inf_env × infer_st) (Option locs × mlstring) :=
  let (tn, (ienv, next_id)) := st;
  let decs2 := add_pp_decs (type_names.pp_fixes tn) decs;
  match infer_ds ienv decs2 (init_infer_state (infer_st.next_id_fupd (K next_id) ARB)) with
  | (v1, inf_st) =>
    match v1 with
    | .M_success decs_ienv =>
      let (prints, tn2) := val_prints tn ienv decs_ienv;
      let ienv2 := extend_dec_ienv decs_ienv ienv;
      let (print_decs_ext, i_st) := add_prints_from_opts prints ([], ienv2, inf_st);
      M_success (APPEND decs2 (REVERSE print_decs_ext), tn2, i_st)
    | .M_failure x =>
      match infer_ds ienv decs (init_infer_state (infer_st.next_id_fupd (K next_id) ARB)) with
      | (v, inf_st3) =>
        match v with
        | .M_success ienv3 =>
          let (decs_ext, i_st) :=
            add_err_message (strcat (implode (lit "adding type pp funs: ")) (Prod.snd x)) []
              (extend_dec_ienv ienv3 ienv, inf_st3);
          M_success (APPEND decs (REVERSE decs_ext), tn, i_st)
        | .M_failure v3 => M_failure v3

/- HOL4: read_next_dec = [Dlet NoLocs Pany (App Opapp [App Opderef [Var (Long «Repl» (Short «readNextString»))]; Con NONE []])] -/
def read_next_dec : List dec :=
  [Dlet NoLocs Pany
      (App Opapp
        [App Opderef
            [Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "readNextString"))))],
          Con none []])]

/- HOL4: ∀types decs.
    add_print_then_read types decs =
    case add_print_features types decs of
      M_success (new_decs,tn,ienv,inf_st) =>
        (case infer_ds ienv read_next_dec inf_st of
           (M_success read_ienv,inf_st2) =>
             M_success (new_decs ++ read_next_dec,tn,extend_dec_ienv read_ienv ienv,inf_st2.next_id)
         | (M_failure x,inf_st2) => M_failure x)
    | M_failure x => M_failure x -/
def add_print_then_read (types : type_names × inf_env × Nat) (decs : List dec) : exc (List dec × type_names × inf_env × Nat) (Option locs × mlstring) :=
  match add_print_features types decs with
  | .M_success v1 =>
    (match v1 with
    | (new_decs, v4) =>
      match v4 with
      | (tn, v6) =>
        match v6 with
        | (ienv, inf_st) =>
          match infer_ds ienv read_next_dec inf_st with
          | (v, inf_st2) =>
            match v with
            | .M_success read_ienv =>
              M_success (APPEND new_decs read_next_dec, tn, extend_dec_ienv read_ienv ienv, infer_st.next_id inf_st2)
            | .M_failure x => M_failure x)
  | .M_failure x => M_failure x

end printTweaks

namespace Aux.M16PartT
open infer (inf_env infer_st extend_dec_ienv infer_d infer_ds)
open «namespace» (nsAppend nsEmpty)
open ml_monadBase (M_success M_failure)

def emptyEnv : inf_env := ⟨nsEmpty, nsEmpty, nsEmpty⟩

theorem extend_empty_left (a : inf_env) : extend_dec_ienv emptyEnv a = a := by
  rcases a with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  rfl

theorem extend_empty_right (a : inf_env) : extend_dec_ienv a emptyEnv = a := by
  rcases a with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  simp [extend_dec_ienv, emptyEnv, nsEmpty, nsAppend]

theorem extend_assoc (a b c : inf_env) :
    extend_dec_ienv (extend_dec_ienv a b) c = extend_dec_ienv a (extend_dec_ienv b c) := by
  have assoc {m n v : Type} (x y z : «namespace».«namespace» m n v) :
      nsAppend (nsAppend x y) z = nsAppend x (nsAppend y z) := by
    cases x; cases y; cases z
    simp [nsAppend, List.append_assoc]
  simp only [extend_dec_ienv, assoc]

theorem infer_nil (a : inf_env) (s : infer_st) :
    infer_ds a [] s = (M_success emptyEnv, s) := by
  rw [infer_ds]
  rfl

theorem infer_cons (a : inf_env) (d : ast.dec) (ds : List ast.dec) (s : infer_st) :
    infer_ds a (d :: ds) s =
      match infer_d a d s with
      | (.M_success b, t) =>
        match infer_ds (extend_dec_ienv b a) ds t with
        | (.M_success c, u) => (M_success (extend_dec_ienv c b), u)
        | (.M_failure x, u) => (M_failure x, u)
      | (.M_failure x, t) => (M_failure x, t) := by
  rw [infer_ds]
  change ml_monadBase.st_ex_bind (infer_d a d) (fun b =>
    ml_monadBase.st_ex_bind (infer_ds (extend_dec_ienv b a) ds) (fun c =>
      ml_monadBase.st_ex_return (extend_dec_ienv c b))) s = _
  simp only [ml_monadBase.st_ex_bind, ml_monadBase.st_ex_return]
  rcases infer_d a d s with ⟨b | x, t⟩
  · simp only
    rcases infer_ds (extend_dec_ienv b a) ds t with ⟨c | y, u⟩ <;> rfl
  · rfl

end Aux.M16PartT

namespace printTweaks
open Aux.M16PartT
open HOL
open addPrintVals (type_names)
open ast (dec locs)
open infer (extend_dec_ienv inf_env infer_ds infer_st init_infer_state)
open infer_t (infer_t)
open ml_monadBase (M_failure M_success exc)
open mlstring (mlstring)
open typeSystem (t)

/- HOL4: (v1 with inf_v := v2.inf_v).inf_v = v2.inf_v ∧ (v1 with inf_v := v2.inf_v).inf_c = v2.inf_c ∧ (v1 with inf_v := v2.inf_v).inf_t = v2.inf_t ⇒
  v1 with inf_v := v2.inf_v = v2 -/
theorem eq_inf_x (v2 : inf_env) (v1 : inf_env) :
    inf_env.inf_v { v1 with inf_v := inf_env.inf_v v2 } = inf_env.inf_v v2 ∧
        inf_env.inf_c { v1 with inf_v := inf_env.inf_v v2 } = inf_env.inf_c v2 ∧
          inf_env.inf_t { v1 with inf_v := inf_env.inf_v v2 } = inf_env.inf_t v2 →
      { v1 with inf_v := inf_env.inf_v v2 } = v2 := by
  cases v1
  cases v2
  simp

/- HOL4: ∀xs ys ienv st.
    infer_ds ienv (xs ++ ys) st =
    case infer_ds ienv xs st of
      (M_success ienv2,y) =>
        (case infer_ds (extend_dec_ienv ienv2 ienv) ys y of
           (M_success ienv3,y) => (M_success (extend_dec_ienv ienv3 ienv2),y)
         | (M_failure x,y) => (M_failure x,y))
    | (M_failure x,y) => (M_failure x,y) -/
theorem infer_ds_append (xs : List dec) (ys : List dec) (ienv : inf_env) (st : infer_st) :
    infer_ds ienv (APPEND xs ys) st =
      match infer_ds ienv xs st with
      | (v1, y) =>
        match v1 with
        | .M_success ienv2 =>
          (match infer_ds (extend_dec_ienv ienv2 ienv) ys y with
          | (v, y) =>
            match v with
            | .M_success ienv3 => (M_success (extend_dec_ienv ienv3 ienv2), y)
            | .M_failure x => (M_failure x, y))
        | .M_failure x => (M_failure x, y) := by
  induction xs generalizing ienv st with
  | nil =>
    simp only [APPEND, List.nil_append, infer_nil, extend_empty_left]
    rcases infer_ds ienv ys st with ⟨a | x, t⟩ <;> simp only [extend_empty_right]
  | cons d xs ih =>
    rw [show APPEND (d :: xs) ys = d :: APPEND xs ys from rfl, infer_cons, infer_cons]
    rcases infer.infer_d ienv d st with ⟨a | x, t⟩
    · simp only [ih]
      rcases infer_ds (extend_dec_ienv a ienv) xs t with ⟨b | x, u⟩
      · simp only [extend_assoc]
        rcases infer_ds (extend_dec_ienv b (extend_dec_ienv a ienv)) ys u with ⟨c | x, w⟩ <;>
          simp only [extend_assoc]
      · rfl
    · rfl

/- HOL4: add_err_message s decs_ext (extend_dec_ienv ienv init_ienv,inf_st) = (decs_ext2,st2) ∧
  infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv,inf_st) ⇒
  ∃ienv_res inf_st2 ienv2.
    st2 = (ienv_res,inf_st2) ∧ infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2,inf_st2) ∧
    ienv_res = extend_dec_ienv ienv2 init_ienv -/
theorem add_err_message_infer (s : mlstring) (decs_ext : List dec) (ienv : inf_env) (init_ienv : inf_env) (inf_st : infer_st) (decs_ext2 : List dec) (st2 : inf_env × infer_st) (init_inf_st : infer_st) :
    add_err_message s decs_ext (extend_dec_ienv ienv init_ienv, inf_st) = (decs_ext2, st2) ∧
        infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv, inf_st) →
      ∃ ienv_res inf_st2 ienv2,
        st2 = (ienv_res, inf_st2) ∧
          infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) ∧
            ienv_res = extend_dec_ienv ienv2 init_ienv := by
  rintro ⟨h, hi⟩
  simp only [add_err_message] at h
  rcases he : infer_ds (extend_dec_ienv ienv init_ienv) [print_failure_message s] inf_st
    with ⟨a | x, t⟩ <;> rw [he] at h <;> cases h
  · refine ⟨_, _, extend_dec_ienv a ienv, rfl, ?_, (extend_assoc _ _ _).symm⟩
    change infer_ds init_ienv (print_failure_message s :: decs_ext).reverse _ = _
    rw [List.reverse_cons, ← APPEND, infer_ds_append, hi]
    simp only [he]
  · exact ⟨_, _, ienv, rfl, hi, rfl⟩

/- HOL4: ∀opts decs_ext ienv inf_st decs_ext2 ienv_res inf_st2.
    add_print_from_opts nm opts (decs_ext,extend_dec_ienv ienv init_ienv,inf_st) = (decs_ext2,st2) ∧
    infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv,inf_st) ⇒
    ∃ienv_res inf_st2 ienv2.
      st2 = (ienv_res,inf_st2) ∧ infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2,inf_st2) ∧
      ienv_res = extend_dec_ienv ienv2 init_ienv -/
theorem add_print_from_opts_infer {α β : Type} (nm : mlstring) (init_ienv : inf_env) (st2 : inf_env × infer_st) (init_inf_st : infer_st) (opts : List dec) (decs_ext : List dec) (ienv : inf_env) (inf_st : infer_st) (decs_ext2 : List dec) (ienv_res : α) (inf_st2 : β) :
    add_print_from_opts nm opts (decs_ext, extend_dec_ienv ienv init_ienv, inf_st) = (decs_ext2, st2) ∧
        infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv, inf_st) →
      ∃ ienv_res inf_st2 ienv2,
        st2 = (ienv_res, inf_st2) ∧
          infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) ∧
            ienv_res = extend_dec_ienv ienv2 init_ienv := by
  induction opts generalizing decs_ext ienv inf_st with
  | nil =>
    rw [add_print_from_opts]
    exact add_err_message_infer _ _ _ _ _ _ _ _
  | cons d opts ih =>
    rintro ⟨h, hi⟩
    rw [add_print_from_opts] at h
    rcases he : infer_ds (extend_dec_ienv ienv init_ienv) [d] inf_st with ⟨a | x, t⟩ <;>
      simp only [he] at h
    · cases h
      refine ⟨_, _, extend_dec_ienv a ienv, rfl, ?_, (extend_assoc _ _ _).symm⟩
      simp only [REVERSE, List.reverse_cons]
      rw [← APPEND, infer_ds_append, hi]
      simp only [he]
    · generalize ha : add_err_message _ _ _ = result at h
      rcases result with ⟨ds', st'⟩
      obtain ⟨_, s', b, rfl, hb, rfl⟩ :=
        add_err_message_infer _ _ _ _ _ _ _ _ ⟨ha, hi⟩
      exact ih _ _ _ ⟨h, hb⟩

/- HOL4: ∀opts decs_ext ienv inf_st decs_ext2 st2 ienv_res inf_st2.
    add_prints_from_opts opts (decs_ext,extend_dec_ienv ienv init_ienv,inf_st) = (decs_ext2,st2) ∧
    infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv,inf_st) ⇒
    ∃ienv_res inf_st2 ienv2.
      st2 = (ienv_res,inf_st2) ∧ infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2,inf_st2) ∧ ienv_res = extend_dec_ienv ienv2 init_ienv -/
theorem add_prints_from_opts_infer {β α : Type} (init_ienv : inf_env) (init_inf_st : infer_st) (opts : List (mlstring × List dec)) (decs_ext : List dec) (ienv : inf_env) (inf_st : infer_st) (decs_ext2 : List dec) (st2 : inf_env × infer_st) (ienv_res : α) (inf_st2 : β) :
    add_prints_from_opts opts (decs_ext, extend_dec_ienv ienv init_ienv, inf_st) = (decs_ext2, st2) ∧
        infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv, inf_st) →
      ∃ ienv_res inf_st2 ienv2,
        st2 = (ienv_res, inf_st2) ∧
          infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) ∧
            ienv_res = extend_dec_ienv ienv2 init_ienv := by
  induction opts generalizing decs_ext ienv inf_st with
  | nil =>
    rintro ⟨h, hi⟩
    rw [add_prints_from_opts] at h
    cases h
    exact ⟨_, _, ienv, rfl, hi, rfl⟩
  | cons p opts ih =>
    rcases p with ⟨nm, ds⟩
    rintro ⟨h, hi⟩
    rw [add_prints_from_opts] at h
    obtain ⟨ds', st', ha⟩ : ∃ ds' st', add_print_from_opts nm ds
        (decs_ext, extend_dec_ienv ienv init_ienv, inf_st) = (ds', st') := ⟨_, _, rfl⟩
    rw [ha] at h
    obtain ⟨_, s', b, rfl, hb, rfl⟩ :=
      add_print_from_opts_infer _ _ _ _ _ _ _ _ _ () () ⟨ha, hi⟩
    exact ih _ _ _ ⟨h, hb⟩

/- HOL4: extend_dec_ienv <|inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty|> ienv = ienv -/
theorem extend_none (ienv : inf_env) :
    extend_dec_ienv { inf_v := «namespace».nsEmpty, inf_c := «namespace».nsEmpty, inf_t := «namespace».nsEmpty : inf_env }
        ienv =
      ienv := by
  exact extend_empty_left ienv

/- HOL4: add_err_message s [] (init_ienv,init_inf_st) = (decs_ext2,st2) ⇒
  ∃inf_st2 ienv2. st2 = (extend_dec_ienv ienv2 init_ienv,inf_st2) ∧ infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2,inf_st2) -/
theorem add_err_message_infer2 (s : mlstring) (init_ienv : inf_env) (init_inf_st : infer_st) (decs_ext2 : List dec) (st2 : inf_env × infer_st) :
    add_err_message s [] (init_ienv, init_inf_st) = (decs_ext2, st2) →
      ∃ inf_st2 ienv2,
        st2 = (extend_dec_ienv ienv2 init_ienv, inf_st2) ∧
          infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) := by
  intro h
  obtain ⟨_, st, env, rfl, hi, rfl⟩ :=
    add_err_message_infer s [] emptyEnv init_ienv init_inf_st decs_ext2 st2 init_inf_st
      ⟨by rw [extend_empty_left]; exact h, infer_nil _ _⟩
  exact ⟨st, env, rfl, hi⟩

/- HOL4: ∀decs_ext2 st2.
    add_prints_from_opts xs ([],init_ienv,init_inf_st) = (decs_ext2,st2) ⇒
    ∃inf_st2 ienv2. st2 = (extend_dec_ienv ienv2 init_ienv,inf_st2) ∧ infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2,inf_st2) -/
theorem add_prints_from_opts_infer2 (xs : List (mlstring × List dec)) (init_ienv : inf_env) (init_inf_st : infer_st) (decs_ext2 : List dec) (st2 : inf_env × infer_st) :
    add_prints_from_opts xs ([], init_ienv, init_inf_st) = (decs_ext2, st2) →
      ∃ inf_st2 ienv2,
        st2 = (extend_dec_ienv ienv2 init_ienv, inf_st2) ∧
          infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) := by
  intro h
  obtain ⟨_, st, env, rfl, hi, rfl⟩ :=
    add_prints_from_opts_infer init_ienv init_inf_st xs [] emptyEnv init_inf_st decs_ext2 st2 () ()
      ⟨by rw [extend_empty_left]; exact h, infer_nil _ _⟩
  exact ⟨st, env, rfl, hi⟩

/- HOL4: add_print_features st decs = M_success (decs2,st2) ⇒
  ∃tn ienv next_id tn2 ienv2 inf_st2.
    st = (tn,ienv,next_id) ∧ st2 = (tn2,extend_dec_ienv ienv2 ienv,inf_st2) ∧
    infer_ds ienv decs2 (init_infer_state <|next_id := next_id|>) = (M_success ienv2,inf_st2) -/
theorem add_print_features_succ (st : type_names × inf_env × Nat) (decs : List dec) (decs2 : List dec) (st2 : type_names × inf_env × infer_st) :
    add_print_features st decs = M_success (decs2, st2) →
      ∃ tn ienv next_id tn2 ienv2 inf_st2,
        st = (tn, ienv, next_id) ∧
          st2 = (tn2, extend_dec_ienv ienv2 ienv, inf_st2) ∧
            infer_ds ienv decs2 (init_infer_state { (ARB : infer_st) with next_id := next_id }) =
              (M_success ienv2, inf_st2) := by
  rcases st with ⟨tn, env, n⟩
  let start := init_infer_state { (ARB : infer_st) with next_id := n }
  intro h
  refine ⟨tn, env, n, ?_⟩
  have combine (ds : List dec) (a : inf_env) (s : infer_st) (ext : List dec)
      (tn' : type_names) (out : inf_env × infer_st)
      (ha : infer_ds env ds start = (M_success a, s))
      (hb : ∃ t b, out = (extend_dec_ienv b (extend_dec_ienv a env), t) ∧
        infer_ds (extend_dec_ienv a env) (REVERSE ext) s = (M_success b, t))
      (he : (APPEND ds (REVERSE ext), tn', out) = (decs2, st2)) :
      ∃ tn2 ienv2 inf_st2, (tn, env, n) = (tn, env, n) ∧
        st2 = (tn2, extend_dec_ienv ienv2 env, inf_st2) ∧
        infer_ds env decs2 start = (M_success ienv2, inf_st2) := by
    obtain ⟨t, b, rfl, hi⟩ := hb
    cases he
    refine ⟨tn', extend_dec_ienv b a, t, rfl, by rw [extend_assoc], ?_⟩
    simp only [infer_ds_append, ha, hi]
  simp only [add_print_features, infer_st.next_id_fupd, K] at h
  rcases ha : infer_ds env (typeDecToPP.add_pp_decs tn.pp_fixes decs) start with
    ⟨a | x, s⟩ <;> simp only [start] at ha <;> simp only [ha] at h
  · generalize hp : add_prints_from_opts _ _ = result at h
    rcases result with ⟨ext, out⟩
    exact combine _ _ _ _ _ _ ha (add_prints_from_opts_infer2 _ _ _ _ _ hp) (exc.M_success.inj h)
  · rcases hb : infer_ds env decs start with ⟨b | y, u⟩ <;>
      simp only [start] at hb <;> simp only [hb] at h
    · generalize hp : add_err_message _ _ _ = result at h
      rcases result with ⟨ext, out⟩
      exact combine _ _ _ _ _ _ hb (add_err_message_infer2 _ _ _ _ _ hp) (exc.M_success.inj h)
    · cases h

/- HOL4: add_print_then_read st decs = M_success (decs2,st2) ⇒
  ∃tn ienv next_id tn2 ienv2 inf_st2.
    st = (tn,ienv,next_id) ∧ st2 = (tn2,extend_dec_ienv ienv2 ienv,inf_st2.next_id) ∧
    infer_ds ienv decs2 (init_infer_state <|next_id := next_id|>) = (M_success ienv2,inf_st2) -/
theorem add_print_then_read_succ (st : type_names × inf_env × Nat) (decs : List dec) (decs2 : List dec) (st2 : type_names × inf_env × Nat) :
    add_print_then_read st decs = M_success (decs2, st2) →
      ∃ tn ienv next_id tn2 ienv2 inf_st2,
        st = (tn, ienv, next_id) ∧
          st2 = (tn2, extend_dec_ienv ienv2 ienv, infer_st.next_id inf_st2) ∧
            infer_ds ienv decs2 (init_infer_state { (ARB : infer_st) with next_id := next_id }) =
              (M_success ienv2, inf_st2) := by
  intro h
  unfold add_print_then_read at h
  rcases hp : add_print_features st decs with ⟨ds, tn', env', s⟩ | x <;> rw [hp] at h
  · obtain ⟨tn, env, n, tn2, a, t, rfl, he, hi⟩ := add_print_features_succ _ _ _ _ hp
    cases he
    rcases hr : infer_ds (extend_dec_ienv a env) read_next_dec s with ⟨b | y, u⟩ <;>
      simp only [hr] at h
    · cases h
      refine ⟨tn, env, n, tn', extend_dec_ienv b a, u, rfl, by rw [extend_assoc], ?_⟩
      simp only [infer_ds_append, hi, hr]
    · cases h
  · cases h

/- HOL4: (∀env ds st x st2. infer_ds env ds st = (M_success x,st2) ∧ P st ⇒ P st2) ⇒
  (∀s ds env inf_st x y. add_err_message s ds (env,inf_st) = (x,y) ∧ P inf_st ⇒ P (SND y)) ∧
  (∀opts nm ds env inf_st x y. add_print_from_opts nm opts (ds,env,inf_st) = (x,y) ∧ P inf_st ⇒ P (SND y)) ∧
  (∀xs ds env inf_st x y. add_prints_from_opts xs (ds,env,inf_st) = (x,y) ∧ P inf_st ⇒ P (SND y)) ∧
  ∀st ds x.
    add_print_features st ds = M_success x ∧ P (init_infer_state <|next_id := SND (SND st)|>) ⇒ P (SND (SND (SND x))) -/
theorem print_features_infer_st_invs (P : infer_st → Prop) :
    (∀ (env : inf_env) (ds : List dec) (st : infer_st) (x : inf_env) (st2 : infer_st),
        infer_ds env ds st = (M_success x, st2) ∧ P st → P st2) →
      (∀ (s : mlstring) (ds : List dec) (env : inf_env) (inf_st : infer_st) (x : List dec) (y : inf_env × infer_st),
          add_err_message s ds (env, inf_st) = (x, y) ∧ P inf_st → P (Prod.snd y)) ∧
        (∀ (opts : List dec) (nm : mlstring) (ds : List dec) (env : inf_env) (inf_st : infer_st) (x : List dec)
            (y : inf_env × infer_st),
            add_print_from_opts nm opts (ds, env, inf_st) = (x, y) ∧ P inf_st → P (Prod.snd y)) ∧
          (∀ (xs : List (mlstring × List dec)) (ds : List dec) (env : inf_env) (inf_st : infer_st) (x : List dec)
              (y : inf_env × infer_st), add_prints_from_opts xs (ds, env, inf_st) = (x, y) ∧ P inf_st → P (Prod.snd y)) ∧
            ∀ (st : type_names × inf_env × Nat) (ds : List dec) (x : List dec × type_names × inf_env × infer_st),
              add_print_features st ds = M_success x ∧
                  P (init_infer_state { (ARB : infer_st) with next_id := Prod.snd (Prod.snd st) }) →
                P (Prod.snd (Prod.snd (Prod.snd x))) := by
  intro preserve
  have herr : ∀ s ds env st x y,
      add_err_message s ds (env, st) = (x, y) ∧ P st → P y.2 := by
    rintro s ds env st x y ⟨h, hs⟩
    simp only [add_err_message] at h
    rcases he : infer_ds env [print_failure_message s] st with ⟨a | err, t⟩ <;>
      simp only [he] at h <;> cases h
    · exact preserve _ _ _ _ _ ⟨he, hs⟩
    · exact hs
  have hopt : ∀ opts nm ds env st x y,
      add_print_from_opts nm opts (ds, env, st) = (x, y) ∧ P st → P y.2 := by
    intro opts nm
    induction opts with
    | nil =>
      intro ds env st x y
      rw [add_print_from_opts]
      exact herr _ _ _ _ _ _
    | cons d opts ih =>
      rintro ds env st x y ⟨h, hs⟩
      rw [add_print_from_opts] at h
      rcases he : infer_ds env [d] st with ⟨a | err, t⟩ <;> simp only [he] at h
      · cases h
        exact preserve _ _ _ _ _ ⟨he, hs⟩
      · generalize ha : add_err_message _ _ _ = result at h
        rcases result with ⟨ds', env', t'⟩
        exact ih ds' env' t' x y ⟨h, herr _ _ _ _ _ _ ⟨ha, hs⟩⟩
  refine ⟨herr, hopt, ?_, ?_⟩
  · intro xs
    induction xs with
    | nil =>
      rintro ds env st x y ⟨h, hs⟩
      rw [add_prints_from_opts] at h
      cases h
      exact hs
    | cons p xs ih =>
      rcases p with ⟨nm, opts⟩
      rintro ds env st x y ⟨h, hs⟩
      rw [add_prints_from_opts] at h
      generalize ha : add_print_from_opts _ _ _ = result at h
      rcases result with ⟨ds', env', t'⟩
      exact ih _ _ _ _ _ ⟨h, hopt _ _ _ _ _ _ _ ⟨ha, hs⟩⟩
  · rintro st ds ⟨ds', out⟩ ⟨h, hs⟩
    obtain ⟨tn, env, n, tn', a, t, rfl, rfl, hi⟩ := add_print_features_succ _ _ _ _ h
    exact preserve _ _ _ _ _ ⟨hi, hs⟩

end printTweaks
