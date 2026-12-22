import CakeML.Aux.M7PartB.Initializers
noncomputable section
namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate evaluateProps ml_prog Aux.Programs
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {φ : Type}

theorem prefix75 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329]
      PrettyPrinterProg.PrettyPrinterProg_env_43
      { startState ffi po with next_type_stamp := 8, next_exn_stamp := 5 } := by
  have h := prefix67 ffi po
  have h := extendDecls PrettyPrinterProg.PrettyPrinterProg_env_36 h
    (ppInit (by rw [← Aux.M6PartD.getEq]; rfl) (by rw [← Aux.M6PartD.getEq]; rfl) (by rw [← Aux.M6PartD.getEq]; rfl) (by rw [← Aux.M6PartD.getEq]; rfl)) rfl
  have h := stepDecl dec_323 PrettyPrinterProg.PrettyPrinterProg_env_37 h rfl rfl rfl
  have h := stepDecl dec_324 PrettyPrinterProg.PrettyPrinterProg_env_38 h rfl rfl rfl
  have h := stepDecl dec_325 PrettyPrinterProg.PrettyPrinterProg_env_39 h rfl rfl rfl
  have h := stepDecl dec_326 PrettyPrinterProg.PrettyPrinterProg_env_40 h rfl rfl rfl
  have h := stepDecl dec_327 PrettyPrinterProg.PrettyPrinterProg_env_41 h rfl rfl rfl
  have h := stepDecl dec_328 PrettyPrinterProg.PrettyPrinterProg_env_42 h rfl rfl rfl
  have h := stepDecl dec_329 PrettyPrinterProg.PrettyPrinterProg_env_43 h rfl rfl rfl
  exact h

theorem prefix76 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355]
      RatProg.RatProg_env_23
      { startState ffi po with next_type_stamp := 9, next_exn_stamp := 5 } := by
  have h := prefix75 ffi po
  have g1 := enterDecls h
  have g1 := stepDecl dec_330 RatProg.RatProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_331 RatProg.RatProg_env_0 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g3 := enterDecls g2
  have g3 := stepDecl dec_332 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_333 RatProg.RatProg_env_1 g3 rfl rfl rfl
  have g3 := stepDecl dec_334 RatProg.RatProg_env_2 g3 rfl rfl rfl
  have g3 := stepDecl dec_335 RatProg.RatProg_env_3 g3 rfl rfl rfl
  have g3 := stepDecl dec_336 RatProg.RatProg_env_4 g3 rfl rfl rfl
  have g3 := stepDecl dec_337 RatProg.RatProg_env_5 g3 rfl rfl rfl
  have g3 := stepDecl dec_338 RatProg.RatProg_env_6 g3 rfl rfl rfl
  have g3 := stepDecl dec_339 RatProg.RatProg_env_7 g3 rfl rfl rfl
  have g3 := stepDecl dec_340 RatProg.RatProg_env_8 g3 rfl rfl rfl
  have g3 := stepDecl dec_341 RatProg.RatProg_env_9 g3 rfl rfl rfl
  have g3 := stepDecl dec_342 RatProg.RatProg_env_10 g3 rfl rfl rfl
  have g3 := stepDecl dec_343 RatProg.RatProg_env_11 g3 rfl rfl rfl
  have g3 := stepDecl dec_344 RatProg.RatProg_env_12 g3 rfl rfl rfl
  have g3 := stepDecl dec_345 RatProg.RatProg_env_13 g3 rfl rfl rfl
  have g3 := stepDecl dec_346 RatProg.RatProg_env_14 g3 rfl rfl rfl
  have g3 := stepDecl dec_347 RatProg.RatProg_env_15 g3 rfl rfl rfl
  have g3 := stepDecl dec_348 RatProg.RatProg_env_16 g3 rfl rfl rfl
  have g3 := stepDecl dec_349 RatProg.RatProg_env_17 g3 rfl rfl rfl
  have g3 := stepDecl dec_350 RatProg.RatProg_env_18 g3 rfl rfl rfl
  have g3 := stepDecl dec_351 RatProg.RatProg_env_19 g3 rfl rfl rfl
  have g3 := stepDecl dec_352 RatProg.RatProg_env_20 g3 rfl rfl rfl
  have g3 := stepDecl dec_353 RatProg.RatProg_env_21 g3 rfl rfl rfl
  have g2 := finishModule RatProg.RatProg_env_22 (mlit "Rat") g2 g3 rfl
  have g2 := stepDecl dec_332 RatProg.RatProg_env_22 g2 rfl rfl rfl
  have h := finishLocal RatProg.RatProg_env_23 h g1 g2 rfl
  exact h

theorem prefix77 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375]
      CharProg.CharProg_env_17
      { startState ffi po with next_type_stamp := 9, next_exn_stamp := 5 } := by
  have h := prefix76 ffi po
  have g1 := enterDecls h
  have g1 := stepDecl dec_356 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_357 CharProg.CharProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_358 CharProg.CharProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_359 CharProg.CharProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_360 CharProg.CharProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_361 CharProg.CharProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_362 CharProg.CharProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_363 CharProg.CharProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_364 CharProg.CharProg_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_365 CharProg.CharProg_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_366 CharProg.CharProg_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_367 CharProg.CharProg_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_368 CharProg.CharProg_env_10 g1 rfl rfl rfl
  have g1 := stepDecl dec_369 CharProg.CharProg_env_11 g1 rfl rfl rfl
  have g1 := stepDecl dec_370 CharProg.CharProg_env_12 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := extendDecls CharProg.CharProg_env_13 g2
    (vectorInit (by rw [← Aux.M6PartD.getEq]; rfl) (by rw [← Aux.M6PartD.getEq]; rfl) (by rw [← Aux.M6PartD.getEq]; rfl)) rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_372 CharProg.CharProg_env_14 g3 rfl rfl rfl
  have g1 := finishLocal CharProg.CharProg_env_15 g1 g2 g3 rfl
  have g1 := stepDecl dec_374 CharProg.CharProg_env_16 g1 rfl rfl rfl
  have h := finishModule CharProg.CharProg_env_17 (mlit "Char") h g1 rfl
  exact h

theorem prefix83 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375, dec_396, dec_397, dec_418, dec_419,
       dec_434, dec_488]
      ArrayProg.ArrayProg_env_52
      { startState ffi po with next_type_stamp := 9, next_exn_stamp := 5 } := by
  have h := prefix77 ffi po
  have g1 := enterDecls h
  have g1 := stepDecl dec_376 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_377 Word64Prog.Word64Prog_env g1 rfl rfl rfl
  have g1 := stepDecl dec_378 Word64Prog.Word64Prog_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_379 Word64Prog.Word64Prog_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_380 Word64Prog.Word64Prog_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_381 Word64Prog.Word64Prog_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_382 Word64Prog.Word64Prog_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_383 Word64Prog.Word64Prog_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_384 Word64Prog.Word64Prog_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_385 Word64Prog.Word64Prog_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_386 Word64Prog.Word64Prog_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_387 Word64Prog.Word64Prog_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_388 Word64Prog.Word64Prog_env_10 g1 rfl rfl rfl
  have g1 := stepDecl dec_389 Word64Prog.Word64Prog_env_11 g1 rfl rfl rfl
  have g1 := stepDecl dec_390 Word64Prog.Word64Prog_env_12 g1 rfl rfl rfl
  have g1 := stepDecl dec_391 Word64Prog.Word64Prog_env_13 g1 rfl rfl rfl
  have g1 := stepDecl dec_392 Word64Prog.Word64Prog_env_14 g1 rfl rfl rfl
  have g1 := stepDecl dec_393 Word64Prog.Word64Prog_env_15 g1 rfl rfl rfl
  have g1 := stepDecl dec_394 Word64Prog.Word64Prog_env_16 g1 rfl rfl rfl
  have g1 := stepDecl dec_395 Word64Prog.Word64Prog_env_17 g1 rfl rfl rfl
  have h := finishModule Word64Prog.Word64Prog_env_18 (mlit "Word64") h g1 rfl
  have h := stepDecl dec_397 Word64Prog.Word64Prog_env_18 h rfl rfl rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_398 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_399 Word8Prog.Word8Prog_env g1 rfl rfl rfl
  have g1 := stepDecl dec_400 Word8Prog.Word8Prog_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_401 Word8Prog.Word8Prog_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_402 Word8Prog.Word8Prog_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_403 Word8Prog.Word8Prog_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_404 Word8Prog.Word8Prog_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_405 Word8Prog.Word8Prog_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_406 Word8Prog.Word8Prog_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_407 Word8Prog.Word8Prog_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_408 Word8Prog.Word8Prog_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_409 Word8Prog.Word8Prog_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_410 Word8Prog.Word8Prog_env_10 g1 rfl rfl rfl
  have g1 := stepDecl dec_411 Word8Prog.Word8Prog_env_11 g1 rfl rfl rfl
  have g1 := stepDecl dec_412 Word8Prog.Word8Prog_env_12 g1 rfl rfl rfl
  have g1 := stepDecl dec_413 Word8Prog.Word8Prog_env_13 g1 rfl rfl rfl
  have g1 := stepDecl dec_414 Word8Prog.Word8Prog_env_14 g1 rfl rfl rfl
  have g1 := stepDecl dec_415 Word8Prog.Word8Prog_env_15 g1 rfl rfl rfl
  have g1 := stepDecl dec_416 Word8Prog.Word8Prog_env_16 g1 rfl rfl rfl
  have g1 := stepDecl dec_417 Word8Prog.Word8Prog_env_17 g1 rfl rfl rfl
  have h := finishModule Word8Prog.Word8Prog_env_18 (mlit "Word8") h g1 rfl
  have h := stepDecl dec_419 Word8Prog.Word8Prog_env_18 h rfl rfl rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_420 Word8ArrayProg.Word8ArrayProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_421 Word8ArrayProg.Word8ArrayProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_422 Word8ArrayProg.Word8ArrayProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_423 Word8ArrayProg.Word8ArrayProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_424 Word8ArrayProg.Word8ArrayProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_425 Word8ArrayProg.Word8ArrayProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_426 Word8ArrayProg.Word8ArrayProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_427 Word8ArrayProg.Word8ArrayProg_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_428 Word8ArrayProg.Word8ArrayProg_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_429 Word8ArrayProg.Word8ArrayProg_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_430 Word8ArrayProg.Word8ArrayProg_env_9 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_431 Word8ArrayProg.Word8ArrayProg_env_10 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_432 Word8ArrayProg.Word8ArrayProg_env_11 g3 rfl rfl rfl
  have g1 := finishLocal Word8ArrayProg.Word8ArrayProg_env_12 g1 g2 g3 rfl
  have h := finishModule Word8ArrayProg.Word8ArrayProg_env_13 (mlit "Word8Array") h g1 rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_435 empty_env g1 rfl rfl rfl
  have g1 := stepDecl dec_436 ArrayProg.ArrayProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_437 ArrayProg.ArrayProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_438 ArrayProg.ArrayProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_439 ArrayProg.ArrayProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_440 ArrayProg.ArrayProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_441 ArrayProg.ArrayProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_442 ArrayProg.ArrayProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_443 ArrayProg.ArrayProg_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_444 ArrayProg.ArrayProg_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_445 ArrayProg.ArrayProg_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_446 ArrayProg.ArrayProg_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_447 ArrayProg.ArrayProg_env_10 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g2 := stepDecl dec_448 ArrayProg.ArrayProg_env_11 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_449 ArrayProg.ArrayProg_env_12 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_450 ArrayProg.ArrayProg_env_13 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_451 ArrayProg.ArrayProg_env_14 g5 rfl rfl rfl
  have g6 := enterDecls g5
  have g6 := stepDecl dec_452 ArrayProg.ArrayProg_env_15 g6 rfl rfl rfl
  have g7 := enterDecls g6
  have g7 := stepDecl dec_453 ArrayProg.ArrayProg_env_16 g7 rfl rfl rfl
  have g8 := enterDecls g7
  have g8 := stepDecl dec_454 ArrayProg.ArrayProg_env_17 g8 rfl rfl rfl
  have g9 := enterDecls g8
  have g9 := stepDecl dec_455 ArrayProg.ArrayProg_env_18 g9 rfl rfl rfl
  have g10 := enterDecls g9
  have g10 := stepDecl dec_456 ArrayProg.ArrayProg_env_19 g10 rfl rfl rfl
  have g11 := enterDecls g10
  have g11 := stepDecl dec_457 ArrayProg.ArrayProg_env_20 g11 rfl rfl rfl
  have g12 := enterDecls g11
  have g12 := stepDecl dec_458 ArrayProg.ArrayProg_env_21 g12 rfl rfl rfl
  have g13 := enterDecls g12
  have g13 := stepDecl dec_459 ArrayProg.ArrayProg_env_22 g13 rfl rfl rfl
  have g14 := enterDecls g13
  have g14 := stepDecl dec_460 ArrayProg.ArrayProg_env_23 g14 rfl rfl rfl
  have g15 := enterDecls g14
  have g15 := stepDecl dec_461 ArrayProg.ArrayProg_env_24 g15 rfl rfl rfl
  have g16 := enterDecls g15
  have g16 := stepDecl dec_462 ArrayProg.ArrayProg_env_25 g16 rfl rfl rfl
  have g17 := enterDecls g16
  have g17 := stepDecl dec_463 ArrayProg.ArrayProg_env_26 g17 rfl rfl rfl
  have g18 := enterDecls g17
  have g18 := stepDecl dec_464 ArrayProg.ArrayProg_env_27 g18 rfl rfl rfl
  have g19 := enterDecls g18
  have g19 := stepDecl dec_465 ArrayProg.ArrayProg_env_28 g19 rfl rfl rfl
  have g20 := enterDecls g19
  have g20 := stepDecl dec_466 ArrayProg.ArrayProg_env_29 g20 rfl rfl rfl
  have g21 := enterDecls g20
  have g21 := stepDecl dec_432 ArrayProg.ArrayProg_env_30 g21 rfl rfl rfl
  have g22 := enterDecls g21
  have g22 := stepDecl dec_467 ArrayProg.ArrayProg_env_31 g22 rfl rfl rfl
  have g23 := enterDecls g22
  have g23 := stepDecl dec_468 ArrayProg.ArrayProg_env_32 g23 rfl rfl rfl
  have g24 := enterDecls g23
  have g24 := stepDecl dec_469 ArrayProg.ArrayProg_env_33 g24 rfl rfl rfl
  have g25 := enterDecls g24
  have g25 := stepDecl dec_470 ArrayProg.ArrayProg_env_34 g25 rfl rfl rfl
  have g26 := enterDecls g25
  have g26 := stepDecl dec_471 ArrayProg.ArrayProg_env_35 g26 rfl rfl rfl
  have g27 := enterDecls g26
  have g27 := stepDecl dec_472 ArrayProg.ArrayProg_env_36 g27 rfl rfl rfl
  have g27 := stepDecl dec_473 ArrayProg.ArrayProg_env_37 g27 rfl rfl rfl
  have g27 := stepDecl dec_474 ArrayProg.ArrayProg_env_38 g27 rfl rfl rfl
  have g25 := finishLocal ArrayProg.ArrayProg_env_39 g25 g26 g27 rfl
  have g23 := finishLocal ArrayProg.ArrayProg_env_40 g23 g24 g25 rfl
  have g21 := finishLocal ArrayProg.ArrayProg_env_41 g21 g22 g23 rfl
  have g19 := finishLocal ArrayProg.ArrayProg_env_42 g19 g20 g21 rfl
  have g17 := finishLocal ArrayProg.ArrayProg_env_43 g17 g18 g19 rfl
  have g15 := finishLocal ArrayProg.ArrayProg_env_44 g15 g16 g17 rfl
  have g13 := finishLocal ArrayProg.ArrayProg_env_45 g13 g14 g15 rfl
  have g11 := finishLocal ArrayProg.ArrayProg_env_46 g11 g12 g13 rfl
  have g9 := finishLocal ArrayProg.ArrayProg_env_47 g9 g10 g11 rfl
  have g7 := finishLocal ArrayProg.ArrayProg_env_48 g7 g8 g9 rfl
  have g5 := finishLocal ArrayProg.ArrayProg_env_49 g5 g6 g7 rfl
  have g3 := finishLocal ArrayProg.ArrayProg_env_50 g3 g4 g5 rfl
  have g1 := finishLocal ArrayProg.ArrayProg_env_51 g1 g2 g3 rfl
  have h := finishModule ArrayProg.ArrayProg_env_52 (mlit "Array") h g1 rfl
  exact h

theorem prefix86 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375, dec_396, dec_397, dec_418, dec_419,
       dec_434, dec_488, dec_489, dec_490, dec_565]
      MapProg.MapProg_env_74
      { startState ffi po with next_type_stamp := 11, next_exn_stamp := 5 } := by
  have h := prefix83 ffi po
  have h := stepDecl dec_489 MapProg.MapProg_env h rfl rfl rfl
  have h := stepDecl dec_490 MapProg.MapProg_env_0 h rfl rfl rfl
  have g1 := enterDecls h
  have g1 := stepDecl dec_491 MapProg.MapProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_492 MapProg.MapProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_493 MapProg.MapProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_494 MapProg.MapProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_495 MapProg.MapProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_496 MapProg.MapProg_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_497 MapProg.MapProg_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_498 MapProg.MapProg_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_499 MapProg.MapProg_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_500 MapProg.MapProg_env_10 g1 rfl rfl rfl
  have g1 := stepDecl dec_501 MapProg.MapProg_env_11 g1 rfl rfl rfl
  have g1 := stepDecl dec_502 MapProg.MapProg_env_12 g1 rfl rfl rfl
  have g1 := stepDecl dec_503 MapProg.MapProg_env_13 g1 rfl rfl rfl
  have g1 := stepDecl dec_504 MapProg.MapProg_env_14 g1 rfl rfl rfl
  have g1 := stepDecl dec_505 MapProg.MapProg_env_15 g1 rfl rfl rfl
  have g1 := stepDecl dec_506 MapProg.MapProg_env_16 g1 rfl rfl rfl
  have g1 := stepDecl dec_507 MapProg.MapProg_env_17 g1 rfl rfl rfl
  have g1 := stepDecl dec_508 MapProg.MapProg_env_18 g1 rfl rfl rfl
  have g1 := stepDecl dec_509 MapProg.MapProg_env_19 g1 rfl rfl rfl
  have g1 := stepDecl dec_510 MapProg.MapProg_env_20 g1 rfl rfl rfl
  have g1 := stepDecl dec_511 MapProg.MapProg_env_21 g1 rfl rfl rfl
  have g1 := stepDecl dec_512 MapProg.MapProg_env_22 g1 rfl rfl rfl
  have g1 := stepDecl dec_513 MapProg.MapProg_env_23 g1 rfl rfl rfl
  have g1 := stepDecl dec_514 MapProg.MapProg_env_24 g1 rfl rfl rfl
  have g1 := stepDecl dec_515 MapProg.MapProg_env_25 g1 rfl rfl rfl
  have g1 := stepDecl dec_516 MapProg.MapProg_env_26 g1 rfl rfl rfl
  have g1 := stepDecl dec_517 MapProg.MapProg_env_27 g1 rfl rfl rfl
  have g1 := stepDecl dec_518 MapProg.MapProg_env_28 g1 rfl rfl rfl
  have g1 := stepDecl dec_519 MapProg.MapProg_env_29 g1 rfl rfl rfl
  have g1 := stepDecl dec_520 MapProg.MapProg_env_30 g1 rfl rfl rfl
  have g1 := extendDecls MapProg.MapProg_env_31 g1
    (tipInit (by rw [← Aux.M6PartD.getEq]; rfl)) rfl
  have g1 := stepDecl dec_522 MapProg.MapProg_env_32 g1 rfl rfl rfl
  have g1 := stepDecl dec_523 MapProg.MapProg_env_33 g1 rfl rfl rfl
  have g1 := stepDecl dec_524 MapProg.MapProg_env_34 g1 rfl rfl rfl
  have g1 := stepDecl dec_525 MapProg.MapProg_env_35 g1 rfl rfl rfl
  have g1 := stepDecl dec_526 MapProg.MapProg_env_36 g1 rfl rfl rfl
  have g1 := stepDecl dec_527 MapProg.MapProg_env_37 g1 rfl rfl rfl
  have g1 := stepDecl dec_528 MapProg.MapProg_env_38 g1 rfl rfl rfl
  have g1 := stepDecl dec_529 MapProg.MapProg_env_39 g1 rfl rfl rfl
  have g1 := stepDecl dec_530 MapProg.MapProg_env_40 g1 rfl rfl rfl
  have g1 := stepDecl dec_531 MapProg.MapProg_env_41 g1 rfl rfl rfl
  have g1 := stepDecl dec_532 MapProg.MapProg_env_42 g1 rfl rfl rfl
  have g1 := stepDecl dec_533 MapProg.MapProg_env_43 g1 rfl rfl rfl
  have g1 := stepDecl dec_534 MapProg.MapProg_env_44 g1 rfl rfl rfl
  have g1 := stepDecl dec_535 MapProg.MapProg_env_45 g1 rfl rfl rfl
  have g1 := stepDecl dec_536 MapProg.MapProg_env_46 g1 rfl rfl rfl
  have g1 := stepDecl dec_537 MapProg.MapProg_env_47 g1 rfl rfl rfl
  have g1 := stepDecl dec_538 MapProg.MapProg_env_48 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g3 := enterDecls g2
  have g3 := stepDecl dec_539 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_540 MapProg.MapProg_env_49 g3 rfl rfl rfl
  have g3 := stepDecl dec_541 MapProg.MapProg_env_50 g3 rfl rfl rfl
  have g3 := stepDecl dec_542 MapProg.MapProg_env_51 g3 rfl rfl rfl
  have g3 := stepDecl dec_543 MapProg.MapProg_env_52 g3 rfl rfl rfl
  have g3 := stepDecl dec_544 MapProg.MapProg_env_53 g3 rfl rfl rfl
  have g3 := stepDecl dec_545 MapProg.MapProg_env_54 g3 rfl rfl rfl
  have g3 := stepDecl dec_546 MapProg.MapProg_env_55 g3 rfl rfl rfl
  have g3 := stepDecl dec_547 MapProg.MapProg_env_56 g3 rfl rfl rfl
  have g3 := stepDecl dec_548 MapProg.MapProg_env_57 g3 rfl rfl rfl
  have g3 := stepDecl dec_549 MapProg.MapProg_env_58 g3 rfl rfl rfl
  have g3 := stepDecl dec_550 MapProg.MapProg_env_59 g3 rfl rfl rfl
  have g3 := stepDecl dec_551 MapProg.MapProg_env_60 g3 rfl rfl rfl
  have g3 := stepDecl dec_552 MapProg.MapProg_env_61 g3 rfl rfl rfl
  have g3 := stepDecl dec_553 MapProg.MapProg_env_62 g3 rfl rfl rfl
  have g3 := stepDecl dec_554 MapProg.MapProg_env_63 g3 rfl rfl rfl
  have g3 := stepDecl dec_555 MapProg.MapProg_env_64 g3 rfl rfl rfl
  have g3 := stepDecl dec_556 MapProg.MapProg_env_65 g3 rfl rfl rfl
  have g3 := stepDecl dec_557 MapProg.MapProg_env_66 g3 rfl rfl rfl
  have g3 := stepDecl dec_558 MapProg.MapProg_env_67 g3 rfl rfl rfl
  have g3 := stepDecl dec_559 MapProg.MapProg_env_68 g3 rfl rfl rfl
  have g3 := stepDecl dec_560 MapProg.MapProg_env_69 g3 rfl rfl rfl
  have g3 := stepDecl dec_561 MapProg.MapProg_env_70 g3 rfl rfl rfl
  have g3 := stepDecl dec_562 MapProg.MapProg_env_71 g3 rfl rfl rfl
  have g3 := stepDecl dec_563 MapProg.MapProg_env_72 g3 rfl rfl rfl
  have g2 := finishModule MapProg.MapProg_env_73 (mlit "Map") g2 g3 rfl
  have g2 := stepDecl dec_539 MapProg.MapProg_env_73 g2 rfl rfl rfl
  have h := finishLocal MapProg.MapProg_env_74 h g1 g2 rfl
  exact h

theorem prefix89 (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env (startState ffi po)
      [dec_0, dec_1, dec_2, dec_3, dec_4, dec_5, dec_6, dec_7, dec_8,
       dec_9, dec_10, dec_11, dec_12, dec_13, dec_14, dec_15, dec_16, dec_17,
       dec_18, dec_19, dec_20, dec_21, dec_22, dec_23, dec_24, dec_27, dec_28,
       dec_38, dec_52, dec_129, dec_136, dec_177, dec_231, dec_232, dec_233, dec_234,
       dec_235, dec_236, dec_237, dec_238, dec_239, dec_240, dec_241, dec_65, dec_242,
       dec_243, dec_244, dec_245, dec_246, dec_247, dec_248, dec_253, dec_257, dec_258,
       dec_285, dec_310, dec_311, dec_312, dec_313, dec_314, dec_315, dec_316, dec_317,
       dec_318, dec_319, dec_320, dec_321, dec_322, dec_323, dec_324, dec_325, dec_326,
       dec_327, dec_328, dec_329, dec_355, dec_375, dec_396, dec_397, dec_418, dec_419,
       dec_434, dec_488, dec_489, dec_490, dec_565, dec_588, dec_606, dec_614]
      CommandLineProg.CommandLineProg_env_6
      { startState ffi po with next_type_stamp := 13, next_exn_stamp := 5 } := by
  have h := prefix86 ffi po
  have g1 := enterDecls h
  have g1 := stepDecl dec_566 SetProg.SetProg_env g1 rfl rfl rfl
  have g1 := stepDecl dec_491 SetProg.SetProg_env_0 g1 rfl rfl rfl
  have g1 := stepDecl dec_492 SetProg.SetProg_env_1 g1 rfl rfl rfl
  have g1 := stepDecl dec_567 SetProg.SetProg_env_2 g1 rfl rfl rfl
  have g1 := stepDecl dec_493 SetProg.SetProg_env_3 g1 rfl rfl rfl
  have g1 := stepDecl dec_494 SetProg.SetProg_env_4 g1 rfl rfl rfl
  have g1 := stepDecl dec_495 SetProg.SetProg_env_5 g1 rfl rfl rfl
  have g1 := stepDecl dec_496 SetProg.SetProg_env_6 g1 rfl rfl rfl
  have g1 := stepDecl dec_497 SetProg.SetProg_env_7 g1 rfl rfl rfl
  have g1 := stepDecl dec_498 SetProg.SetProg_env_8 g1 rfl rfl rfl
  have g1 := stepDecl dec_499 SetProg.SetProg_env_9 g1 rfl rfl rfl
  have g1 := stepDecl dec_500 SetProg.SetProg_env_10 g1 rfl rfl rfl
  have g1 := stepDecl dec_501 SetProg.SetProg_env_11 g1 rfl rfl rfl
  have g1 := stepDecl dec_502 SetProg.SetProg_env_12 g1 rfl rfl rfl
  have g1 := stepDecl dec_503 SetProg.SetProg_env_13 g1 rfl rfl rfl
  have g1 := stepDecl dec_504 SetProg.SetProg_env_14 g1 rfl rfl rfl
  have g1 := stepDecl dec_505 SetProg.SetProg_env_15 g1 rfl rfl rfl
  have g1 := stepDecl dec_506 SetProg.SetProg_env_16 g1 rfl rfl rfl
  have g1 := stepDecl dec_507 SetProg.SetProg_env_17 g1 rfl rfl rfl
  have g1 := stepDecl dec_508 SetProg.SetProg_env_18 g1 rfl rfl rfl
  have g1 := stepDecl dec_509 SetProg.SetProg_env_19 g1 rfl rfl rfl
  have g1 := stepDecl dec_510 SetProg.SetProg_env_20 g1 rfl rfl rfl
  have g1 := stepDecl dec_511 SetProg.SetProg_env_21 g1 rfl rfl rfl
  have g1 := stepDecl dec_512 SetProg.SetProg_env_22 g1 rfl rfl rfl
  have g1 := stepDecl dec_513 SetProg.SetProg_env_23 g1 rfl rfl rfl
  have g1 := stepDecl dec_514 SetProg.SetProg_env_24 g1 rfl rfl rfl
  have g1 := stepDecl dec_515 SetProg.SetProg_env_25 g1 rfl rfl rfl
  have g1 := stepDecl dec_516 SetProg.SetProg_env_26 g1 rfl rfl rfl
  have g1 := stepDecl dec_517 SetProg.SetProg_env_27 g1 rfl rfl rfl
  have g1 := stepDecl dec_518 SetProg.SetProg_env_28 g1 rfl rfl rfl
  have g1 := stepDecl dec_519 SetProg.SetProg_env_29 g1 rfl rfl rfl
  have g1 := stepDecl dec_520 SetProg.SetProg_env_30 g1 rfl rfl rfl
  have g1 := extendDecls SetProg.SetProg_env_31 g1
    (tipInit (by rw [← Aux.M6PartD.getEq]; rfl)) rfl
  have g1 := stepDecl dec_522 SetProg.SetProg_env_32 g1 rfl rfl rfl
  have g1 := stepDecl dec_523 SetProg.SetProg_env_33 g1 rfl rfl rfl
  have g1 := stepDecl dec_524 SetProg.SetProg_env_34 g1 rfl rfl rfl
  have g1 := stepDecl dec_527 SetProg.SetProg_env_35 g1 rfl rfl rfl
  have g1 := stepDecl dec_528 SetProg.SetProg_env_36 g1 rfl rfl rfl
  have g1 := stepDecl dec_529 SetProg.SetProg_env_37 g1 rfl rfl rfl
  have g1 := stepDecl dec_532 SetProg.SetProg_env_38 g1 rfl rfl rfl
  have g1 := stepDecl dec_533 SetProg.SetProg_env_39 g1 rfl rfl rfl
  have g1 := stepDecl dec_534 SetProg.SetProg_env_40 g1 rfl rfl rfl
  have g1 := stepDecl dec_535 SetProg.SetProg_env_41 g1 rfl rfl rfl
  have g1 := stepDecl dec_537 SetProg.SetProg_env_42 g1 rfl rfl rfl
  have g1 := stepDecl dec_538 SetProg.SetProg_env_43 g1 rfl rfl rfl
  have g2 := enterDecls g1
  have g3 := enterDecls g2
  have g3 := stepDecl dec_568 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_569 SetProg.SetProg_env_44 g3 rfl rfl rfl
  have g3 := stepDecl dec_570 SetProg.SetProg_env_45 g3 rfl rfl rfl
  have g3 := stepDecl dec_571 SetProg.SetProg_env_46 g3 rfl rfl rfl
  have g3 := stepDecl dec_572 SetProg.SetProg_env_47 g3 rfl rfl rfl
  have g3 := stepDecl dec_573 SetProg.SetProg_env_48 g3 rfl rfl rfl
  have g3 := stepDecl dec_574 SetProg.SetProg_env_49 g3 rfl rfl rfl
  have g3 := stepDecl dec_575 SetProg.SetProg_env_50 g3 rfl rfl rfl
  have g3 := stepDecl dec_576 SetProg.SetProg_env_51 g3 rfl rfl rfl
  have g3 := stepDecl dec_577 SetProg.SetProg_env_52 g3 rfl rfl rfl
  have g3 := stepDecl dec_578 SetProg.SetProg_env_53 g3 rfl rfl rfl
  have g3 := stepDecl dec_579 SetProg.SetProg_env_54 g3 rfl rfl rfl
  have g3 := stepDecl dec_580 SetProg.SetProg_env_55 g3 rfl rfl rfl
  have g3 := stepDecl dec_581 SetProg.SetProg_env_56 g3 rfl rfl rfl
  have g3 := stepDecl dec_582 SetProg.SetProg_env_57 g3 rfl rfl rfl
  have g3 := stepDecl dec_583 SetProg.SetProg_env_58 g3 rfl rfl rfl
  have g3 := stepDecl dec_584 SetProg.SetProg_env_59 g3 rfl rfl rfl
  have g3 := stepDecl dec_585 SetProg.SetProg_env_60 g3 rfl rfl rfl
  have g3 := stepDecl dec_586 SetProg.SetProg_env_61 g3 rfl rfl rfl
  have g2 := finishModule SetProg.SetProg_env_62 (mlit "Set") g2 g3 rfl
  have g2 := stepDecl dec_568 SetProg.SetProg_env_62 g2 rfl rfl rfl
  have h := finishLocal SetProg.SetProg_env_63 h g1 g2 rfl
  have g1 := enterDecls h
  have g2 := enterDecls g1
  have g2 := stepDecl dec_589 HashtableProg.HashtableProg_env g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_590 empty_env g3 rfl rfl rfl
  have g3 := stepDecl dec_591 HashtableProg.HashtableProg_env_0 g3 rfl rfl rfl
  have g3 := stepDecl dec_592 HashtableProg.HashtableProg_env_1 g3 rfl rfl rfl
  have g3 := stepDecl dec_593 HashtableProg.HashtableProg_env_2 g3 rfl rfl rfl
  have g3 := stepDecl dec_594 HashtableProg.HashtableProg_env_3 g3 rfl rfl rfl
  have g4 := enterDecls g3
  have g4 := stepDecl dec_595 HashtableProg.HashtableProg_env_4 g4 rfl rfl rfl
  have g5 := enterDecls g4
  have g5 := stepDecl dec_596 HashtableProg.HashtableProg_env_5 g5 rfl rfl rfl
  have g5 := stepDecl dec_597 HashtableProg.HashtableProg_env_6 g5 rfl rfl rfl
  have g6 := enterDecls g5
  have g6 := stepDecl dec_598 HashtableProg.HashtableProg_env_7 g6 rfl rfl rfl
  have g7 := enterDecls g6
  have g8 := enterDecls g7
  have g8 := stepDecl dec_599 HashtableProg.HashtableProg_env_8 g8 rfl rfl rfl
  have g8 := stepDecl dec_600 HashtableProg.HashtableProg_env_9 g8 rfl rfl rfl
  have g9 := enterDecls g8
  have g9 := stepDecl dec_601 HashtableProg.HashtableProg_env_10 g9 rfl rfl rfl
  have g7 := finishLocal HashtableProg.HashtableProg_env_11 g7 g8 g9 rfl
  have g5 := finishLocal HashtableProg.HashtableProg_env_12 g5 g6 g7 rfl
  have g3 := finishLocal HashtableProg.HashtableProg_env_13 g3 g4 g5 rfl
  have g1 := finishLocal HashtableProg.HashtableProg_env_14 g1 g2 g3 rfl
  have h := finishModule HashtableProg.HashtableProg_env_15 (mlit "Hashtable") h g1 rfl
  have g1 := enterDecls h
  have g2 := enterDecls g1
  have g2 := stepDecl dec_607 CommandLineProg.CommandLineProg_env g2 rfl rfl rfl
  have g2 := stepDecl dec_608 CommandLineProg.CommandLineProg_env_0 g2 rfl rfl rfl
  have g2 := stepDecl dec_609 CommandLineProg.CommandLineProg_env_1 g2 rfl rfl rfl
  have g3 := enterDecls g2
  have g3 := stepDecl dec_610 CommandLineProg.CommandLineProg_env_2 g3 rfl rfl rfl
  have g3 := stepDecl dec_611 CommandLineProg.CommandLineProg_env_3 g3 rfl rfl rfl
  have g3 := stepDecl dec_612 CommandLineProg.CommandLineProg_env_4 g3 rfl rfl rfl
  have g1 := finishLocal CommandLineProg.CommandLineProg_env_5 g1 g2 g3 rfl
  have h := finishModule CommandLineProg.CommandLineProg_env_6 (mlit "CommandLine") h g1 rfl
  exact h

end Aux.M7PartB
