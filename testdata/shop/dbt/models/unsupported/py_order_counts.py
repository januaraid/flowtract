# Unsupported: a Python model.
def model(dbt, session):
    dbt.config(materialized="table", submission_method="bigframes")
    orders = dbt.ref("valid_orders")
    return orders
