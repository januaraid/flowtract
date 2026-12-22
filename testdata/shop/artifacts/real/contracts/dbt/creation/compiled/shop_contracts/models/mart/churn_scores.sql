

SELECT
  customer_id,
  score
FROM ML.PREDICT(
  MODEL `flowtract-fixture.ml.churn`,
  (SELECT customer_id FROM `flowtract-fixture`.`raw`.`customers`))